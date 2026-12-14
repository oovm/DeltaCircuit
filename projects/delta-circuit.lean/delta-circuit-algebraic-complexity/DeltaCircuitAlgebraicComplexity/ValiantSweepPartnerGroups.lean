import DeltaCircuitAlgebraicComplexity.ValiantSweepPartnerCount

/-! If all expensive partners look like negatives of the anchor up
to small corrections, every subset must obey the same coefficient law. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {X Y J K : Type} [Field K] [Fintype J] {n : ℕ} {A : J → X → Y → K} {j : J}

def partnerSum (A : J → X → Y → K) (j : J) (S : Finset J) (a : K) (x : X) (y : Y) :=
  a * A j x y + ∑ k ∈ S, A k x y

omit [Fintype J] in
theorem partner_corrections (S : Finset J) (cheap : ∀ k ∈ S, ¬ BoxHigh (A j + A k) n) :
    ∃ r, Separated (partnerSum A j S S.card) r ∧ r ≤ S.card * n := by
  have small (k) (hk : k ∈ S) : ∃ r, Separated (A j + A k) r ∧ r ≤ n := by
    by_contra miss
    exact cheap k hk fun r hr => lt_of_not_ge fun h => miss ⟨r,hr,h⟩
  choose! r cost cap using small
  have eq : partnerSum A j S S.card = fun x y => ∑ k ∈ S, (A j + A k) x y := by
    funext x y
    simp only [partnerSum,Pi.add_apply,sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [eq]
  exact ⟨_,separated_batch S cost,by simpa only [smul_eq_mul] using sum_le_card_nsmul S r n cap⟩

theorem partner_residual (first : BoxHigh (A j) (Fintype.card J * n))
    (S : Finset J) (cheap : ∀ k ∈ S, ¬ BoxHigh (A j + A k) n)
    (a : K) (ne : a ≠ S.card) :
    BoxHigh (partnerSum A j S a) ((Fintype.card J - S.card) * n) := by
  obtain ⟨r,cost,cap⟩ := partner_corrections S cheap
  have neg := (Separated.single (fun _ : X => (-1 : K)) (fun _ : Y => (1 : K))).mul cost
  rw [one_mul] at neg
  have diff : BoxHigh (fun x y => partnerSum A j S a x y +
      (-1 : K) * 1 * partnerSum A j S S.card x y) (Fintype.card J * n) := by
    apply box_one_factor first
      (Separated.single (fun _ : X => (a - (S.card : K))⁻¹) (fun _ : Y => (1 : K)))
    intro x y
    have eq : partnerSum A j S a x y + (-1 : K) * 1 * partnerSum A j S S.card x y =
        (a - (S.card : K)) * A j x y := by unfold partnerSum; ring
    rw [eq,mul_one,← mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr ne),one_mul]
  intro s low
  have gap := diff _ (low.add neg)
  have room := Nat.mul_le_mul_right n (card_le_univ S)
  rw [Nat.sub_mul]
  omega

def PartnerProfile (A : J → X → Y → K) (j k : J) (n : ℕ) : Prop :=
  BoxHigh (A j + A k) n ∨
    ((hardPartners A j n).card : K) = 1 ∧
    (∀ l ∈ hardPartners A j n, ¬ BoxHigh (A j + A l) n) ∧
    ∀ S ⊆ hardPartners A j n, ∀ a : K,
      (a = S.card → ∃ r, Separated (partnerSum A j S a) r ∧ r ≤ S.card * n) ∧
      (a ≠ S.card → BoxHigh (partnerSum A j S a) ((Fintype.card J - S.card) * n))

theorem partner_profile (zero : ∀ x y, ∑ k, A k x y = 0)
    (first : BoxHigh (A j) (Fintype.card J * n)) :
    ∃ k ∈ hardPartners A j n, PartnerProfile A j k n := by
  by_cases big : ∃ k ∈ hardPartners A j n, BoxHigh (A j + A k) n
  · obtain ⟨k,hk,high⟩ := big
    exact ⟨k,hk,.inl high⟩
  have cheap : ∀ k ∈ hardPartners A j n, ¬ BoxHigh (A j + A k) n :=
    fun k hk high => big ⟨k,hk,high⟩
  obtain ⟨k,diff,high⟩ := box_second_partner zero first
  refine ⟨k,mem_hardPartners.mpr ⟨diff,high⟩,.inr ⟨box_partner_count zero first cheap,cheap,?_⟩⟩
  intro S sub a
  have low := fun l hl => cheap l (sub hl)
  exact ⟨fun eq => eq.symm ▸ partner_corrections S low,partner_residual first S low a⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
