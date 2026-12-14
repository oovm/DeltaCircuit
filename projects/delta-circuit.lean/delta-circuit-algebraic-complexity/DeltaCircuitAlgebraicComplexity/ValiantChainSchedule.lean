import DeltaCircuitAlgebraicComplexity.ValiantChainQuartic

/-! Compare ordinary formulas and branching programs on the same scale.
The witness depends on the scale. Taking a union over scales on both
sides does not preserve the strict inclusion proved here. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial

def AtScale {K : Type} [Field K] (cost : Measure K) (B : ℕ → ℕ) : Set (Family K) :=
  {p | Admissible p ∧ ∃ a : ℕ, ∀ n, cost (p.poly n) (a * B n)}

namespace Chain.Quartic

variable {K : Type} [Field K] {B : ℕ → ℕ}

def index (b : ℕ) : ℕ := Nat.findGreatest (fun k => (k+1)^3 ≤ b) b

theorem fits {b : ℕ} (pos : 0 < b) : (index b+1)^3 ≤ b :=
  Nat.findGreatest_spec (P := fun k => (k+1)^3 ≤ b) (Nat.zero_le b) (by simpa using Nat.succ_le_of_lt pos)

theorem next (b : ℕ) : b < (index b+2)^3 := by
  by_contra! h
  have le : index b+1 ≤ b := by
    have t : index b+2 ≤ (index b+2)^3 := Nat.le_self_pow (by decide) _
    omega
  exact Nat.findGreatest_is_greatest (P := fun k => (k+1)^3 ≤ b)
    (show index b < index b+1 by omega) le h

theorem used (b : ℕ) : b ≤ 8*(index b+1)^3 := by
  have h := Nat.pow_le_pow_left (show index b+2 ≤ 2*(index b+1) by omega) 3
  rw [mul_pow] at h
  exact (next b).le.trans h

def scheduled (K : Type) [Field K] (B : ℕ → ℕ) : Family K where
  vars n := Vars (index (B n))
  finite _ := inferInstance
  poly n := squareEntry K (index (B n))

theorem branch_at (K : Type) [Field K] (pos : ∀ n, 0 < B n) (poly : Bounded B) :
    scheduled K B ∈ AtScale (Computes .branch) B := by
  obtain ⟨a,d,le⟩ := poly
  have fit (n : ℕ) : 2*(index (B n)+1)^3 ≤ 2*a*(n+1)^d := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ((fits (pos n)).trans (le n))
  refine ⟨⟨⟨2*a,d,fun n => ?_⟩,⟨2*a,d,fun n => ?_⟩⟩,14,fun n => ?_⟩
  · apply le_trans _ (fit n)
    change Fintype.card (Vars (index (B n))) ≤ _
    simp only [Vars,Var,Fintype.card_prod,Fintype.card_fin,Fintype.card_option]
    generalize index (B n) = k
    calc
      _ ≤ (2*(k+1))*((k+1)*(k+1)) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  · apply (squareEntry_homogeneous K _).totalDegree_le.trans
    apply le_trans _ (fit n)
    have h : index (B n)+1 ≤ (index (B n)+1)^3 := Nat.le_self_pow (by decide) _
    omega
  · apply (branch K (slots (index (B n))) (0 : Fin (index (B n)+1)) 0).weaken
    apply le_trans _ (Nat.mul_le_mul_left 14 (fits (pos n)))
    simp only [slots,List.length_append,List.length_ofFn,List.length_singleton,Fintype.card_fin]
    generalize index (B n) = k
    calc
      _ ≤ (2*(k+1))*((k+1)*((k+1)*7)) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

theorem formula_excluded (K : Type) [Field K] (unbounded : ∀ t, ∃ n, t ≤ B n) :
    scheduled K B ∉ AtScale Formula B := by
  rintro ⟨_,a,h⟩
  obtain ⟨n,hn⟩ := unbounded ((2*(16*a+3)+2)^3)
  have big : 2*(16*a+3) < index (B n) := by
    by_contra! short
    exact (next (B n)).not_ge ((Nat.pow_le_pow_left (Nat.add_le_add_right short 2) 3).trans hn)
  have low := lower (K := K) (n := index (B n)) (d := 16*a+3) (by omega) (h n)
  have up := Nat.mul_le_mul_left a (used (B n))
  have pos : 0 < (index (B n)+1)^3 := by positivity
  rw [← mul_assoc,a.mul_comm 8] at up
  rw [add_mul, mul_assoc 16 a] at low
  rw [mul_assoc 8 a] at up
  omega

theorem strict_at_scale (K : Type) [Field K] (pos : ∀ n, 0 < B n)
    (poly : Bounded B) (unbounded : ∀ t, ∃ n, t ≤ B n) :
    AtScale (K := K) Formula B ⊂ AtScale (Computes .branch) B := by
  constructor
  · rintro p ⟨adm,a,h⟩
    refine ⟨adm,2*a+1,fun n => (h n).toBranch.weaken ?_⟩
    rw [add_mul,one_mul,mul_assoc]
    exact Nat.add_le_add_left (pos n) _
  · exact fun h => formula_excluded K unbounded (h (branch_at K pos poly))

theorem strict_power (K : Type) [Field K] {d : ℕ} (hd : 0 < d) :
    AtScale (K := K) Formula (fun n => (n+1)^d) ⊂
      AtScale (Computes .branch) (fun n => (n+1)^d) := by
  apply strict_at_scale K (fun n => by positivity) ⟨1,d,fun n => by simp⟩
  exact fun t => ⟨t,(Nat.le_succ t).trans (Nat.le_self_pow hd.ne' _)⟩

end Chain.Quartic
end DeltaCircuit.AlgebraicComplexity.Valiant
