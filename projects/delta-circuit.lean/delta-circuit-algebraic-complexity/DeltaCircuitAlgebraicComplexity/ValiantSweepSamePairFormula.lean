import DeltaCircuitAlgebraicComplexity.ValiantSweepSamePair

/-! A fixed source, with both tests on one partner, at any prescribed
power of the width. Every source has a nonempty set of eligible cuts. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live

theorem triple_power {w : ℕ} (wide : 11 ≤ w) (h : ℕ) :
    w^h + twoCost (w^h*w^h) (w^h*w^h) ≤ w^(h*12+1) := by
  let r := w^h
  have pos : 0 < r := pow_pos (by omega) _
  have bound (i : ℕ) (hi : i ≤ 12) : r^i ≤ r^12 := Nat.pow_le_pow_right pos hi
  have h₁ := bound 1 (by decide)
  have h₂ := bound 2 (by decide)
  have h₄ := bound 4 (by decide)
  have h₆ := bound 6 (by decide)
  have h₈ := bound 8 (by decide)
  have h₁₀ := bound 10 (by decide)
  rw [pow_one] at h₁
  rw [pow_succ,pow_mul]
  apply le_trans _ (Nat.mul_le_mul_left (r^12) wide)
  change r + twoCost (r*r) (r*r) ≤ r^12 * 11
  rw [show twoCost (r*r) (r*r) = r^12 + 2*r^10 + r^8 + r^6 + 2*r^4 + 3*r^2 by
    unfold twoCost; ring]
  omega

theorem triple_scale {w G p : ℕ} (wide : 11 ≤ w) (few : G < w^p) (h : ℕ) :
    tripleBudget G (w^h) (twoCost (w^h*w^h) (w^h*w^h)) < w^(p*3+(h*12+1)) := by
  have le : G^2 ≤ G^3 := by
    by_cases hz : G = 0
    · simp [hz]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  rw [pow_add w (p*3),pow_mul w p 3]
  unfold tripleBudget
  apply lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)
  rw [← mul_add]
  exact (Nat.mul_le_mul_left _ (triple_power wide h)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left few (by decide)) (pow_pos (by omega) _))

variable {Q K : Type} [Field K] [Fintype Q] {a b : Q} {d m h t : ℕ}

def SamePairTable (K : Type) [Field K] (d m h t : ℕ) (a b : Q) : Prop :=
  (∃ c, WideAt d m t c) ∧
  ∃ g : Atom d t → Ports Q d → K, Pure g ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z) ∧
    FixedSource g m (Fintype.card Q ^ h)

theorem formula_same_pair [DecidableEq Q]
    (small : Formula (entry K (List.range (d+1)) a b) (2^t))
    (long : 2^m < 2*(d+1)) (hd : m ≤ d)
    (few : let n := Fintype.card Q ^ h
           tripleBudget (allowance d t) n (twoCost (n*n) (n*n)) < Fintype.card Q ^ m) :
    SamePairTable K d m h t a b := by
  obtain ⟨g,pure,eq⟩ := atom_expansion (products_of_formula List.nodup_range (by simp) small)
  obtain ⟨u,hu,root⟩ := oriented t long
  let _ : Nonempty Q := ⟨a⟩
  refine ⟨⟨fun i => u i.1,fun i => ⟨(hu i.1).1,root _,?_⟩⟩,g,pure,eq,?_⟩
  · rw [← across_card]
    exact (hu i.1).2
  apply fixed_source pure eq hd (Nat.one_le_pow _ _ Fintype.card_pos)
  apply lt_of_le_of_lt _ few
  unfold tripleBudget
  have le := atom_count d t
  gcongr

theorem collapse_same_pair (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ h d W : ℕ, let p := 8*k+1; let m := p*3+(h*12+1)
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ allowance d t < w^p ∧
          ∀ a b : Fin w, SamePairTable K d m h t a b := by
  obtain ⟨_,A,k,form⟩ := Chain.collapse small (Path.family_in_vbp K)
  refine ⟨k,fun h d W hd long => ?_⟩
  obtain ⟨w,t,wide,fit,few⟩ := Live.scale A k d (8*k+1) (W+10)
  rw [Nat.choose_self,mul_one] at few
  refine ⟨w,t,by omega,few,fun a b => ?_⟩
  obtain ⟨_,tr,cost⟩ := Path.project_formula (branch K (List.range (d+1)) a b) (form _)
  have bound : Formula (entry K (List.range (d+1)) a b) (2^t) := ⟨_,tr,cost.trans fit⟩
  apply formula_same_pair bound long hd
  simp only [Fintype.card_fin]
  exact triple_scale (by omega) few h

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
