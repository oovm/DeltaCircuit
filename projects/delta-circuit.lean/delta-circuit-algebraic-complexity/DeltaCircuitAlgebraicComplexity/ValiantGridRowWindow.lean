import DeltaCircuitAlgebraicComplexity.ValiantGridSparseReadout
import DeltaCircuitAlgebraicComplexity.ValiantGridLineProbe

/-! Keep a product of allowed local letters. A wire needs only two live
ends, so a power of the target needs at most two bits per wire per copy. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K A B : Type} [Field K] [Fintype A] [Fintype B]

def FitsRows (z : Format (Arena d) K) (r : ℕ) : Prop :=
  ∃ P : Arena d → z.alphabet → Prop,
    (∀ a, z.data a ≠ 0 → ∀ i, P i (a i)) ∧
    ∃ _ : Fintype {a : Arena d → z.alphabet // ∀ i, P i (a i)},
      Fintype.card {a : Arena d → z.alphabet // ∀ i, P i (a i)} ≤ 2^r

theorem FitsRows.pair {z w : Format (Arena d) K} {r t : ℕ}
    (h : FitsRows z r) (g : FitsRows w t) : FitsRows (z.pair w) (r+t) := by
  classical
  let := z.finite
  let := w.finite
  obtain ⟨P,hp,fp,cp⟩ := h
  obtain ⟨Q,hq,fq,cq⟩ := g
  let R (i : Arena d) (a : z.alphabet × w.alphabet) := P i a.1 ∧ Q i a.2
  let S := {a : Arena d → z.alphabet × w.alphabet // ∀ i, R i (a i)}
  let split (a : S) :
      {a : Arena d → z.alphabet // ∀ i, P i (a i)} ×
      {a : Arena d → w.alphabet // ∀ i, Q i (a i)} :=
    (⟨fun i => (a.val i).1,fun i => (a.property i).1⟩,
      ⟨fun i => (a.val i).2,fun i => (a.property i).2⟩)
  have inj : Function.Injective split := by
    intro a b eq
    apply Subtype.ext
    funext i
    exact Prod.ext (congrFun (congrArg (fun v => v.1.val) eq) i)
      (congrFun (congrArg (fun v => v.2.val) eq) i)
  refine ⟨R,?_,inferInstanceAs (Fintype S),?_⟩
  · intro a ne i
    change z.data (fun i => (a i).1) * w.data (fun i => (a i).2) ≠ 0 at ne
    exact ⟨hp _ (left_ne_zero_of_mul ne) i,hq _ (right_ne_zero_of_mul ne) i⟩
  · apply (Fintype.card_le_of_injective split inj).trans
    rw [Fintype.card_prod,pow_add]
    exact Nat.mul_le_mul cp cq

theorem unit_rows (d : ℕ) (K : Type) [Field K] : FitsRows (oneBox (Arena d) K) 0 := by
  classical
  change FitsRows (box (fun _ : Arena d → Unit => (1 : K))) 0
  refine ⟨fun _ _ => True,fun _ _ _ => trivial,
    inferInstanceAs (Fintype {a : Arena d → Unit // ∀ _i : Arena d, True}),?_⟩
  rw [pow_zero]
  change Fintype.card {a : Arena d → Unit // ∀ _i : Arena d, True} ≤ 1
  exact Fintype.card_le_one_iff.mpr (fun _ _ => Subsingleton.elim _ _)

theorem line_rows (K : Type) [Field K] (e : Fin d) : FitsRows (demand K e) 2 := by
  classical
  let P (i : Arena d) (a : Bool) := onLine e true i ∨ a = false
  let S := {a : Arena d → Bool // ∀ i, P i (a i)}
  let ends (a : S) := (a.val (tipAt e true),a.val (tipAt e false))
  have inj : Function.Injective ends := by
    intro a b eq
    apply Subtype.ext
    funext i
    by_cases live : onLine e true i
    · rcases live with rfl | rfl
      · exact congrArg Prod.fst eq
      · exact congrArg Prod.snd eq
    exact ((a.property i).resolve_left live).trans ((b.property i).resolve_left live).symm
  refine ⟨P,?_,inferInstanceAs (Fintype S),?_⟩
  · intro a ne i
    rw [demand_array K e true] at ne
    obtain ⟨u,_,hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    by_cases live : onLine e true i
    · exact Or.inl live
    have eq : share false (onLine e true) u = a := by
      by_contra h
      simp [h] at hu
    exact Or.inr (by rw [← eq]; simp [share,live])
  · change Fintype.card S ≤ 2^2
    exact (Fintype.card_le_of_injective ends inj).trans (by simp)

theorem block_rows (K : Type) [Field K] (l : List (Fin d)) :
    FitsRows (block K l) (2*l.length) := by
  induction l with
  | nil => simpa [block] using unit_rows d K
  | cons i l ih =>
    rw [block,List.length_cons,Nat.mul_succ,add_comm]
    exact (line_rows K i).pair ih

theorem power_rows (K : Type) [Field K] (d m : ℕ) :
    FitsRows (copies (fullBlock d K) m) (2*d*m) := by
  induction m with
  | zero => rw [copies,mul_zero]; exact unit_rows d K
  | succ m ih =>
    rw [copies,Nat.mul_succ,add_comm]
    have h := block_rows K (List.finRange d)
    rw [List.length_finRange] at h
    exact h.pair ih

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
