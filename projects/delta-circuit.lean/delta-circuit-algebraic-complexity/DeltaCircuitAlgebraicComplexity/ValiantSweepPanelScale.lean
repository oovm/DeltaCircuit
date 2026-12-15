import DeltaCircuitAlgebraicComplexity.ValiantSweepPanelSource

/-! Every internal node contributes at most 13 r^6, regardless
of the relative sizes of the two subtrees. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live ChoiceTree
open scoped Classical

variable {w r p h G L : ℕ}

theorem panel_cap (pos : 1 ≤ r) (s t : ℕ) :
    panelCost r s t ≤ 13*r^6*s*t := by
  have le (i : ℕ) (hi : i ≤ 6) : r^i ≤ r^6 := Nat.pow_le_pow_right pos hi
  calc
    _ = (r^2 + 6*r^3 + 3*r^4 + 2*r^5 + r^6)*s*t := by unfold panelCost crossCost; ring
    _ ≤ (r^6 + 6*r^6 + 3*r^6 + 2*r^6 + r^6)*s*t := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      have := le 2 (by decide)
      have := le 3 (by decide)
      have := le 4 (by decide)
      have := le 5 (by decide)
      omega
    _ = _ := by ring

theorem panel_power (wide : 13 ≤ w) (a b : ℕ) :
    panelCost (w^p) (w^a) (w^b) ≤ w^(1+p*6+a+b) := by
  have step := panel_cap (Nat.one_le_pow p w (by omega)) (w^a) (w^b)
  rw [pow_add,pow_add,pow_add,pow_one,pow_mul]
  exact step.trans (by gcongr)

def groupExponent (p h L : ℕ) := (1+p*6)*(L-1) + (p+h)*L

theorem group_power (wide : 13 ≤ w) (few : G ≤ w^p) (h : ℕ) (T : ChoiceTree)
    (size : T.leaves ≤ L) :
    groupBudget (w^p) ((G-1)*w^h) T ≤ w ^ groupExponent p h L := by
  have pos : 0 < w := by omega
  suffices grow : groupBudget (w^p) ((G-1)*w^h) T ≤ w ^ groupExponent p h T.leaves by
    apply grow.trans
    apply Nat.pow_le_pow_right pos
    unfold groupExponent
    gcongr
  clear size
  induction T with
  | leaf =>
    simp only [leaves,groupExponent,tsub_self,mul_zero,zero_add,mul_one,groupBudget,pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans few)
  | fork e l u il iu =>
    have eq : groupExponent p h (l.leaves+u.leaves) =
        1+p*6+groupExponent p h l.leaves+groupExponent p h u.leaves := by
      have cnt : l.leaves+u.leaves-1 = 1+(l.leaves-1)+(u.leaves-1) := by
        have := leaves_pos l
        have := leaves_pos u
        omega
      unfold groupExponent
      rw [cnt]
      ring
    rw [groupBudget,leaves,eq]
    exact (panel_mono il iu le_rfl).trans (panel_power wide _ _)

theorem common_gap (wide : 13 ≤ w) (few : G ≤ w^p) (h : ℕ) :
    G * (w^h + twoCost (w^p) (w^h)) < w^(p*5 + h*2 + 1) := by
  have wp : 0 < w := by omega
  let a := w^p
  let b := w^h
  have ha : 1 ≤ a := Nat.one_le_pow _ _ wp
  have hb : 1 ≤ b := Nat.one_le_pow _ _ wp
  have h1 : b ≤ a^2*b^2 := by
    simpa using Nat.mul_le_mul (Nat.one_le_pow 2 _ ha) (Nat.pow_le_pow_right hb (by decide : 1 ≤ 2))
  have h2 : b ≤ a^4*b^2 := h1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha (by decide)))
  have h3 : a ≤ a^4*b^2 := by
    simpa using Nat.mul_le_mul (Nat.pow_le_pow_right ha (by decide : 1 ≤ 4)) (Nat.one_le_pow 2 _ hb)
  have bound : twoCost a b ≤ 8*(a^4*b^2) + (a+a) := by
    unfold twoCost
    calc
      _ ≤ (2*a)*(2*a)*(a*(a*b*b)+a^2*b^2) + (a+a) := by
        have hh : 1+a ≤ 2*a := by omega
        gcongr
      _ = _ := by ring
  calc
    G * (b + twoCost a b) ≤ a * (11*(a^4*b^2)) := Nat.mul_le_mul few (by omega)
    _ = 11 * w^(p*5+h*2) := by unfold a b; rw [pow_add,pow_mul,pow_mul]; ring
    _ < w * w^(p*5+h*2) := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos wp _)
    _ = _ := by rw [mul_comm,← pow_succ]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
