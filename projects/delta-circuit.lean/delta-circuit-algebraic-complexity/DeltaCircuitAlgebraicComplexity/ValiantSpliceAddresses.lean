import DeltaCircuitAlgebraicComplexity.ValiantSpliceFibers

/-! Count distinct inputs where different group sums meet. The same
address may be viewed by several groups and several pairs of legal paths. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
open Finset
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype Q] [Fintype J] {a b : Q}
  {d m p : ℕ} {cuts : J → ℕ → Bool} {r : J → ℕ} {f : J → Input Q → K}

def Shared (d m p : ℕ) (f : J → Input Q → K) (z : Input Q) : Prop :=
  m < (faults d z).card + p ∧ ∃ i j, i ≠ j ∧ f i z ≠ 0 ∧ f j z ≠ 0

def addresses (a b : Q) (d m p : ℕ) (cuts : J → ℕ → Bool) (f : J → Input Q → K) :=
  (univ.biUnion fun i => (univ : Finset (PathWord Q d × PathWord Q d)).image
    (fun xy => splice a b (cuts i) xy.1 xy.2)).filter (Shared d m p f)

theorem address_count (wide : ∀ i, m ≤ (across d (cuts i)).card)
    (h : ∀ i, Separated (view a b d (cuts i) (f i)) (r i))
    (eq : ∀ e, target K (List.range (d+1)) a b e = ∑ j, f j e)
    (hp : p ≤ m)
    (t : ℕ) :
    Fintype.card Q ^ d * (t+1) ≤
      (∑ i, r i) * (m.choose p * Fintype.card Q ^ (d-p) + t) * (t+1) +
        Fintype.card J * (addresses a b d m p cuts f).card * Fintype.card Q ^ (d-m) := by
  let A := addresses a b d m p cuts f
  choose S sub size using fun i => exists_subset_card_eq (wide i)
  have paths (x : PathWord Q d) : ∑ i, f i (legal a b x) ≠ 0 := by
    rw [← eq,clean]
    exact one_ne_zero
  apply (combined S size h paths p t).trans
  apply Nat.add_le_add_left
  rw [Nat.mul_assoc]
  have per (i : J) (_ : i ∈ univ) :
      mass (view a b d (cuts i) (f i)) (near (S i) p) ≤ A.card * Fintype.card Q ^ (d-m) := by
    rw [← size i]
    apply mass_bound_on a b (sub i) (f i) A
    intro x y z big nz
    rw [size i] at big
    obtain ⟨_,j,ne,live⟩ := cancel_at eq (card_pos.mp (by omega)) nz
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
      ⟨(x,y),mem_univ _,rfl⟩⟩,big,j,i,ne,live,nz⟩
  have total := sum_le_card_nsmul _ _ _ per
  rw [card_univ,smul_eq_mul] at total
  exact total

theorem amplified {w R N B : ℕ} (pos : 0 < w) (hp : p ≤ m) (hd : m ≤ d)
    (h : ∀ t : ℕ, w^d*(t+1) ≤ R*(B*w^(d-p)+t)*(t+1) + N*w^(d-m)) :
    (w^p - R*(B+1)) * w^((d-p)+(m-p)) ≤ N := by
  let T := w^(d-p)
  have large : 0 < T := pow_pos pos _
  have bound := h (T-1)
  rw [Nat.sub_add_cancel large] at bound
  have inc : T-1 ≤ T := Nat.sub_le _ _
  have aux : w^d*T ≤ R*(B*T+T)*T + N*w^(d-m) :=
    bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right T
      (Nat.mul_le_mul_left R (Nat.add_le_add_left inc (B*T)))) _)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos (d-m))
  rw [Nat.mul_assoc,← pow_add,show d-p+(m-p)+(d-m) = d-p+(d-p) by omega,pow_add]
  rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
  have left : w^p * (T*T) = w^d*T := by
    unfold T
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (hp.trans hd)]
  rw [left,add_comm]
  exact aux.trans (le_of_eq (by unfold T; ring))

theorem many_addresses (wide : ∀ i, m ≤ (across d (cuts i)).card)
    (h : ∀ i, Separated (view a b d (cuts i) (f i)) (r i))
    (eq : ∀ e, target K (List.range (d+1)) a b e = ∑ j, f j e)
    (hp : p ≤ m) (hd : m ≤ d) :
    (Fintype.card Q ^ p - (∑ i, r i) * (m.choose p + 1)) *
      Fintype.card Q ^ ((d-p)+(m-p)) ≤ Fintype.card J * (addresses a b d m p cuts f).card := by
  let _ : Nonempty Q := ⟨a⟩
  exact amplified Fintype.card_pos hp hd (address_count wide h eq hp)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
