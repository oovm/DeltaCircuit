import DeltaCircuitAlgebraicComplexity.ValiantSweepFlipRebuild

/-! Use the entire wrong-input relation, and budget the number of
switches before selecting the source and its partner. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] {d n r w p h G : ℕ} {c : Side} {es : List Side}
  {f : J → Ports Q d → K}

theorem flip_partner [Fintype J] {j : J} (a : Q)
    (quiet : ∀ z, Off z → ∑ k, f k z = 0)
    (one : ∀ e ∈ es, Separated (cutTable e (f j)) 1)
    (hard : Unfillable (f j) c (flipBudget ((Fintype.card J - 1)*n) es.length)) :
    ∃ k, k ≠ j ∧ ∀ v, FlipFamily c es v → Unfillable (f k) v n := by
  let S := univ.erase j
  have eq (z) (hz : Off z) : subtotal f S z = (-f j) z := by
    have sum := sum_erase_add univ (fun k => f k z) (mem_univ j)
    rw [quiet z hz] at sum
    exact eq_neg_of_add_eq_zero_left sum
  have neg (e) (he : e ∈ es) : Separated (cutTable e (-f j)) 1 := by
    have mul := (one e he).mul
      (Separated.single (fun _ : Ports Q d => (-1 : K)) (fun _ : Ports Q d => (1 : K)))
    simp only [mul_one,mul_neg_one] at mul
    exact mul
  have resistant : Unfillable (-f j) c (flipBudget (S.card*n) es.length) := by
    have cnt : S.card = Fintype.card J - 1 := by simp [S]
    rw [cnt]
    intro u ok k cost
    obtain ⟨b,le,rep⟩ := read_scale (show Readable c k u from ⟨k,le_rfl,cost⟩) (-1)
    exact (hard (fun z => u z * (-1)) (fun z bad => by simp [ok z bad]) b rep).trans_le le
  obtain ⟨k,hk,all⟩ := flip_resists a S neg eq resistant
  exact ⟨k,(mem_erase.mp hk).1,all⟩

def flipExponent (b : ℕ) : ℕ → ℕ
  | 0 => b
  | l+1 => flipExponent b l * 2 + 1

theorem flip_scale (wide : 9 ≤ w) (few : G ≤ w^p) (h : ℕ) {l : ℕ} (size : l ≤ r) :
    flipBudget ((G-1)*w^h) l ≤ w ^ flipExponent (p+h) r := by
  have pos : 0 < w := by omega
  have mono : Monotone (flipExponent (p+h)) := by
    apply monotone_nat_of_le_succ
    intro i
    change flipExponent (p+h) i ≤ flipExponent (p+h) i * 2 + 1
    omega
  apply le_trans _ (Nat.pow_le_pow_right pos (mono size))
  induction l with
  | zero =>
    rw [flipBudget,flipExponent,pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans few)
  | succ i ih =>
    have bound := ih (by omega)
    rw [flipBudget,flipExponent,pow_succ,pow_mul]
    apply le_trans _ (Nat.mul_le_mul_left _ wide)
    unfold probeBudget
    let u := w ^ flipExponent (p+h) i
    calc
      _ ≤ (u+(u+u)) * (u+(u+u)) := Nat.mul_le_mul
        (Nat.add_le_add bound (Nat.add_le_add bound bound))
        (Nat.add_le_add bound (Nat.add_le_add bound bound))
      _ = _ := by unfold u; ring

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
