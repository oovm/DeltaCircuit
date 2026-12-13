import DeltaCircuitAlgebraicComplexity.ValiantGridTemplatePrice

/-! A short list of decoders cannot account for every response, even if
one matrix in each template may be changed arbitrarily and the results added. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open JointResponse
variable {d k r : ℕ} {K A J T : Type} [Field K] [Fintype A] [Fintype J] [Fintype T]
  {p : ℝ} {f : Fin k → Tensor (Arena d) A K} {l : Fin k → List (Kind d K)}
  {i j : Fin k} {u : List (Kind d K)}
  {W : Fin k → Submodule K (Tensor (Arena d) A K)}

def decode (z : Format (Arena d) K) (L : Arena d → z.alphabet → A → K) :=
  let := z.finite
  action z.data L

abbrev Matrices (z : Format (Arena d) K) (A : Type) := Arena d → z.alphabet → A → K

def Nearby {z : Format (Arena d) K} (H L : Matrices z A) : Prop :=
  ∃ s : Arena d, ∀ a, a ≠ s → L a = H a

omit [Fintype A] in
theorem Nearby.absorbed {z : Format (Arena d) K} (S : Submodule K (Tensor (Arena d) A K))
    (H : T → Matrices z A) {L : Matrices z A} {t : T} (h : Nearby (H t) L) :
    decode z L ∈ JointResponse.pool S (directions z H) := by
  obtain ⟨s,eq⟩ := h
  have upd : Function.update (H t) s (L s) = L := by
    funext a
    by_cases ha : a = s
    · subst a; rw [Function.update_self]
    · rw [Function.update_of_ne ha,eq a ha]
  have mem := pool_hit S (directions z H) (t,s) (L s)
  change decode z (Function.update (H t) s (L s)) ∈ _ at mem
  rw [upd] at mem
  exact mem

theorem RankBarrier.escape (hard : RankBarrier f l p r)
    (free : ∀ a, FreeSpace (assemble (l a)) (W a)) (base : ∀ a, f a ∈ W a)
    (ne : i ≠ j) (hu : mass u ≤ p)
    (L : J → Matrices (assemble (u ++ l i)) A)
    (diff : f j - ∑ b, decode (assemble (u ++ l i)) (L b) ∈ repairSpace W (Finset.univ.erase j))
    (H : T → Matrices (assemble (u ++ l i)) A)
    (small : Fintype.card T * Fintype.card (Arena d) < 2^r) :
    ∃ b, decode (assemble (u ++ l i)) (L b) ∉
      JointResponse.pool (repairSpace W (Finset.univ.erase j))
        (directions (assemble (u ++ l i)) H) := by
  let z := assemble (u ++ l i)
  let S := repairSpace W (Finset.univ.erase j)
  let P := JointResponse.pool S (directions z H)
  by_contra! all
  have sum : f j ∈ P := by
    have h := P.add_mem ((show S ≤ P from le_sup_left) diff) (P.sum_mem (t := Finset.univ) fun b _ => all b)
    rwa [sub_add_cancel] at h
  have bound := hard.pool_lower free base ne hu (directions z H)
    (fun t M => ⟨Function.update (H t.1) t.2 M,rfl⟩)
    (fun _ : Empty => (0 : Tensor (Arena d) A K)) (fun b => nomatch b) (by simpa using sum)
  have size := operatorRank_le S (directions z H)
  rw [Fintype.card_prod] at size
  have zero := residualRank_le P (fun _ : Empty => (0 : Tensor (Arena d) A K))
  rw [Fintype.card_empty] at zero
  exact small.not_ge (bound.trans (by simpa using Nat.add_le_add size zero))

theorem RankBarrier.cover_lower (hard : RankBarrier f l p r)
    (free : ∀ a, FreeSpace (assemble (l a)) (W a)) (base : ∀ a, f a ∈ W a)
    (ne : i ≠ j) (hu : mass u ≤ p)
    (L : J → Matrices (assemble (u ++ l i)) A)
    (diff : f j - ∑ b, decode (assemble (u ++ l i)) (L b) ∈ repairSpace W (Finset.univ.erase j))
    (H : T → Matrices (assemble (u ++ l i)) A)
    (cover : ∀ b, ∃ t, Nearby (H t) (L b)) :
    2^r ≤ Fintype.card T * Fintype.card (Arena d) := by
  by_contra! small
  obtain ⟨b,out⟩ := hard.escape free base ne hu L diff H small
  obtain ⟨t,h⟩ := cover b
  exact out (h.absorbed _ H)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
