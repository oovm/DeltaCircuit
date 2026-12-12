import DeltaCircuitAlgebraicComplexity.ValiantGridObservation

/-! For every power of a full block, a common internal assignment
reveals all independent terminal bits over an arbitrary field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Terminal
variable {d : ℕ} {K : Type} [Field K] {x y : Format (Arena d) K} {m n : ℕ}

def Reveals (x : Format (Arena d) K) (m : ℕ) : Prop :=
  letI := x.finite
  ∃ a : x.alphabet, Cut.value (ports d) (observe a x.data) = m

theorem reveals_unit (d : ℕ) (K : Type) [Field K] :
    Reveals (oneBox (Arena d) K) 1 :=
  ⟨(),Cut.unit_value (ports d) K⟩

theorem Reveals.pair (h : Reveals x m) (k : Reveals y n) :
    Reveals (x.pair y) (m*n) := by
  let := x.finite
  let := y.finite
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨(a,b),?_⟩
  change Cut.value (ports d) (observe (a,b) (tensor x.data y.data)) = _
  rw [observe_tensor, Cut.product, ha, hb]

theorem observe_demand (K : Type) [Field K] (e : Fin d) :
    observe false (demand K e).data =
      array K (share false (fun p : Port d => p = (e,false) ∨ p = (e,true))) := by
  classical
  let S : Site d → Prop := fun i => i = .inr (e,false) ∨ i = .inr (e,true)
  let T : Port d → Prop := fun p => p = (e,false) ∨ p = (e,true)
  funext z
  change array K (share false (Idle.image (place 0) S)) (Sum.elim (fun _ => false) z) =
    array K (share false T) z
  unfold array
  refine Finset.sum_congr rfl fun b _ => ?_
  have eq : share false (Idle.image (place 0) S) b =
      Sum.elim (fun _ => false) (share false T b) := by
    funext i
    rcases i with ⟨i,v⟩ | p
    · simp [share,Idle.image,place,S]
      split <;> simp
    · simp [share,Idle.image,place,S,T]
  rw [eq]
  simp [funext_iff, Sum.forall]

theorem reveals_demand (K : Type) [Field K] (e : Fin d) : Reveals (demand K e) 2 := by
  refine ⟨false,?_⟩
  change Cut.value (ports d) (observe false (demand K e).data) = 2
  rw [observe_demand, Cut.share_across (ports d) K false
    ⟨⟨e,Or.inl rfl⟩,⟨e,Or.inr rfl⟩⟩, Fintype.card_bool]

theorem reveals_block (K : Type) [Field K] (l : List (Fin d)) :
    Reveals (block K l) (2^l.length) := by
  induction l with
  | nil => rw [List.length_nil, pow_zero]; exact reveals_unit d K
  | cons e l ih => rw [List.length_cons,pow_succ']; exact (reveals_demand K e).pair ih

theorem reveals_copies (d : ℕ) (K : Type) [Field K] (N : ℕ) :
    Reveals (copies (fullBlock d K) N) (2^(d*N)) := by
  have h : Reveals (fullBlock d K) (2^d) := by
    simpa only [fullBlock,List.length_finRange] using reveals_block K (List.finRange d)
  induction N with
  | zero => rw [Nat.mul_zero,pow_zero]; exact reveals_unit d K
  | succ N ih => rw [Nat.mul_succ, Nat.add_comm (d*N) d, pow_add]; exact h.pair ih

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
