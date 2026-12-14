import DeltaCircuitAlgebraicComplexity.ValiantSpliceMass

/-! When a sum agrees with the chain, a distant response by one batch
has to be cancelled at the same address by other batches. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
open Finset Mixed Profile
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype J] {a b : Q} {d m p k : ℕ}
  {f : J → Input Q → K} {blocks : J → List (List ℕ)}

def Partitioned (d m : ℕ) (l : List (List ℕ)) : Prop :=
  l.flatten.Perm (List.range (d+1)) ∧ (∀ u ∈ l, u ≠ []) ∧ m+1 ≤ l.length

theorem Partitioned.test {l : List (List ℕ)} (h : Partitioned d m l) :
    ∃ c, BlockCut.Respects c l ∧ ∃ S ⊆ across d c, S.card = m := by
  obtain ⟨ord,ne,len⟩ := h
  obtain ⟨c,hc,le⟩ := BlockCut.block_coloring ord ne
  exact ⟨c,hc,exists_subset_card_eq (by rw [across_card]; omega)⟩

theorem cancel_at (eq : ∀ e, target K (List.range (d+1)) a b e = ∑ j, f j e)
    {z : Input Q} (bad : (faults d z).Nonempty) {j : J} (nz : f j z ≠ 0) :
    (∑ i ∈ univ.erase j, f i z) = -f j z ∧ ∃ i ≠ j, f i z ≠ 0 := by
  have sum := (eq z).symm.trans (wrong K a b bad)
  rw [← sum_erase_add _ _ (mem_univ j)] at sum
  have neg := eq_neg_of_add_eq_zero_left sum
  obtain ⟨i,hi,live⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ i ∈ univ.erase j, f i z) ≠ 0 by rw [neg]; exact neg_ne_zero.mpr nz)
  exact ⟨neg,i,(mem_erase.mp hi).1,live⟩

variable [Fintype Q] {r : J → ℕ}

/-- The rank budget may already account for all cancellations within
each batch. The witnesses on the two legal paths use this same batch. -/
theorem conflict (valid : ∀ j, Partitioned d m (blocks j))
    (low : ∀ j c, BlockCut.Respects c (blocks j) → Separated (view a b d c (f j)) (r j))
    (eq : ∀ e, target K (List.range (d+1)) a b e = ∑ j, f j e)
    (hp : p ≤ m) (hd : m ≤ d) (few : (∑ j, r j) * m.choose p < Fintype.card Q ^ p) :
    ∃ (j : J) (c : ℕ → Bool) (x y : PathWord Q d), let z := splice a b c x y
      BlockCut.Respects c (blocks j) ∧ f j (legal a b x) ≠ 0 ∧ f j (legal a b y) ≠ 0 ∧
      m < (faults d z).card + p ∧ f j z ≠ 0 ∧
      (∑ i ∈ univ.erase j, f i z) = -f j z ∧ ∃ i ≠ j, f i z ≠ 0 := by
  choose cuts ok sets sub size using fun j => (valid j).test
  have matchPaths (x : PathWord Q d) : ∑ j, f j (legal a b x) ≠ 0 := by
    rw [← eq,clean]
    exact one_ne_zero
  have pos := forced sets size (fun j => low j _ (ok j)) matchPaths (hp.trans hd) few
  obtain ⟨j,x,y,dx,dy,nz,large⟩ := witness size sub pos
  exact ⟨j,cuts j,x,y,ok j,dx,dy,large,nz,cancel_at eq (card_pos.mp (by omega)) nz⟩

/-- It suffices to bound the number of faults at addresses where two
distinct batch sums are both nonzero. -/
theorem bounded_overlap (valid : ∀ j, Partitioned d m (blocks j))
    (low : ∀ j c, BlockCut.Respects c (blocks j) → Separated (view a b d c (f j)) (r j))
    (eq : ∀ e, target K (List.range (d+1)) a b e = ∑ j, f j e)
    (hk : k ≤ m) (hd : m ≤ d)
    (bound : ∀ z i j, i ≠ j → f i z ≠ 0 → f j z ≠ 0 → (faults d z).card ≤ k) :
    Fintype.card Q ^ (m-k) ≤ (∑ j, r j) * m.choose k := by
  rw [← Nat.choose_symm hk]
  by_contra! few
  obtain ⟨j,c,x,y,_,_,_,large,nz,_,i,ne,live⟩ :=
    conflict valid low eq (Nat.sub_le m k) hd few
  have le := bound _ i j ne live nz
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
