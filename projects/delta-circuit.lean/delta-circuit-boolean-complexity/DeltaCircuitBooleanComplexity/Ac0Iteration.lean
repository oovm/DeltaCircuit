import DeltaCircuitBooleanComplexity.Ac0Frontier
import DeltaCircuitBooleanComplexity.ParityAC0

namespace DeltaCircuit.BooleanComplexity

open Ac0Formula (CubeMap)

variable {n m d k r : Nat} {ι : Type} [Fintype ι]

/-- A common restriction has simplified every original site up to level k. -/
def TreeStage (f : ι → BooleanFn n) (level : ι → Nat) (E : CubeMap m n)
    (k w : Nat) : Prop :=
  ∀ i, level i ≤ k → HasTree w (f i ∘ E)

/-- The local induction obligation; its cost is per original site, not per
occurrence of a term in a temporary normal form. -/
def CanAdvance (f : ι → BooleanFn n) (level : ι → Nat) : Prop :=
  ∀ {m k w : Nat} (E : CubeMap m n), TreeStage f level E k w →
    ∀ i, level i ≤ k + 1 → Switchable w (f i ∘ E)

private theorem stage_budget (sites : Nat) (small : sites < 2 ^ d)
    (hd : 2 ≤ d) (hm : 0 < m) (space : m * (16 * d + 1) ≤ n) :
    sites * (8 * (d - 1) * m) ^ d < (n - m) ^ d := by
  have gap : 2 * (8 * (d - 1) * m) ≤ n - m := by
    rw [Nat.mul_comm m, Nat.add_mul, Nat.one_mul] at space
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 16 (Nat.sub_le d 1)))
      (by omega)
  have pos : 0 < 8 * (d - 1) * m := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hm
  calc
    _ < 2 ^ d * (8 * (d - 1) * m) ^ d := Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos pos)
    _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left gap d

/-- One round keeps exactly p free coordinates. Only sites in the new
frontier need a nonconstant representative in the union bound. -/
theorem TreeStage.advance_face {f : ι → BooleanFn n} {level : ι → Nat} {E : CubeMap m n}
    (stage : TreeStage f level E k (d - 1)) (step : CanAdvance f level)
    (small : Fintype.card ι < 2 ^ d) (hd : 2 ≤ d) {p : Nat} (hp : d ≤ p)
    (room : p * (16 * d + 1) ≤ m) :
    ∃ R : CubeMap p m, TreeStage f level (E ∘ R) (k + 1) (d - 1) ∧
      IsFace R := by
  let fs : ι → BooleanFn m := fun i =>
    if level i ≤ k + 1 then f i ∘ E else fun _ => false
  have good (i : ι) : Switchable (d - 1) (fs i) := by
    unfold fs
    split
    · exact step E stage i ‹_›
    · exact Or.inl (Narrow.zero _)
  have smaller : p < m := by
    have h := Nat.mul_le_mul_left p (show 2 ≤ 16 * d + 1 by omega)
    omega
  obtain ⟨R, trees, keeps⟩ := switch_face fs good (by omega : 0 < p) hp smaller
    (stage_budget _ small hd (by omega) room)
  refine ⟨R, fun i hi => ?_, keeps⟩
  simpa only [fs, if_pos hi, Function.comp_assoc] using trees i

/-- At r remaining rounds we reserve d (16d + 1)^r variables. -/
theorem TreeStage.iterate_face {f : ι → BooleanFn n} {level : ι → Nat}
    (step : CanAdvance f level) (small : Fintype.card ι < 2 ^ d) (hd : 2 ≤ d)
    (r : Nat) {E : CubeMap m n} (stage : TreeStage f level E k (d - 1))
    (room : d * (16 * d + 1) ^ r ≤ m) :
    ∃ (p : Nat) (R : CubeMap p m), d ≤ p ∧ TreeStage f level (E ∘ R) (k + r) (d - 1) ∧
      IsFace R := by
  induction r generalizing k m with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at room
    exact ⟨m, id, room, stage, IsFace.identity⟩
  | succ r ih =>
    let q := d * (16 * d + 1) ^ r
    have hq : d ≤ q := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    rw [pow_succ, ← Nat.mul_assoc] at room
    obtain ⟨R, next, keep⟩ := stage.advance_face step small hd hq room
    obtain ⟨p, S, hp, final, preserve⟩ := ih next (le_refl q)
    rw [show k + r.succ = k + 1 + r by omega]
    exact ⟨p, R ∘ S, hp, final, keep.comp preserve⟩

theorem TreeStage.advance {f : ι → BooleanFn n} {level : ι → Nat} {E : CubeMap m n}
    (stage : TreeStage f level E k (d - 1)) (step : CanAdvance f level)
    (small : Fintype.card ι < 2 ^ d) (hd : 2 ≤ d) {p : Nat} (hp : d ≤ p)
    (room : p * (16 * d + 1) ≤ m) :
    ∃ R : CubeMap p m, TreeStage f level (E ∘ R) (k + 1) (d - 1) ∧
      ∀ g : BooleanFn m, FlipsEveryBit g → FlipsEveryBit (g ∘ R) := by
  obtain ⟨R, trees, face⟩ := stage.advance_face step small hd hp room
  exact ⟨R, trees, face.preserves⟩

theorem TreeStage.iterate {f : ι → BooleanFn n} {level : ι → Nat}
    (step : CanAdvance f level) (small : Fintype.card ι < 2 ^ d) (hd : 2 ≤ d)
    (r : Nat) {E : CubeMap m n} (stage : TreeStage f level E k (d - 1))
    (room : d * (16 * d + 1) ^ r ≤ m) :
    ∃ (p : Nat) (R : CubeMap p m), d ≤ p ∧ TreeStage f level (E ∘ R) (k + r) (d - 1) ∧
      ∀ g : BooleanFn m, FlipsEveryBit g → FlipsEveryBit (g ∘ R) := by
  obtain ⟨p, R, hp, trees, face⟩ := stage.iterate_face step small hd r room
  exact ⟨p, R, hp, trees, face.preserves⟩

/-- A single sensitive vertex in each sufficiently large face suffices.
The vertex may depend on all the fixed coordinates of the restriction. -/
def FaceSensitive (d : Nat) (f : BooleanFn n) : Prop :=
  ∀ {p : Nat} (R : CubeMap p n), d ≤ p → IsFace R →
    ∃ x, ∀ i, f (R (flipInput x i)) ≠ f (R x)

theorem FlipsEveryBit.faceSensitive {f : BooleanFn n} (h : FlipsEveryBit f) :
    FaceSensitive d f := by
  intro p R _ face
  refine ⟨fun _ => false, fun i => ?_⟩
  change (f ∘ R) (flipInput _ i) ≠ (f ∘ R) _
  rw [face.preserves f h]
  simp

/-- A completely sensitive output cannot survive as a tree of height < d
when at least d variables remain. The hypotheses are discharged per model. -/
theorem face_sensitive_sites_lower_bound (f : ι → BooleanFn n) (level : ι → Nat)
    (start : TreeStage f level id 0 (d - 1)) (step : CanAdvance f level)
    (out : ι) (target : FaceSensitive d (f out)) (depth : level out ≤ r)
    (hd : 2 ≤ d) (room : d * (16 * d + 1) ^ r ≤ n) :
    2 ^ d ≤ Fintype.card ι := by
  by_contra! small
  obtain ⟨p, R, hp, final, keeps⟩ := start.iterate_face step small hd r room
  obtain ⟨T, short, eval⟩ := final out (by omega)
  obtain ⟨x, sensitive⟩ := target R hp keeps
  have bound := T.sensitivity_le_height x Finset.univ (by
    intro i _
    rw [eval, eval]
    exact sensitive i)
  rw [Finset.card_fin] at bound
  omega

theorem sensitive_sites_lower_bound (f : ι → BooleanFn n) (level : ι → Nat)
    (start : TreeStage f level id 0 (d - 1)) (step : CanAdvance f level)
    (out : ι) (target : FlipsEveryBit (f out)) (depth : level out ≤ r)
    (hd : 2 ≤ d) (room : d * (16 * d + 1) ^ r ≤ n) :
    2 ^ d ≤ Fintype.card ι := by
  exact face_sensitive_sites_lower_bound f level start step out target.faceSensitive depth hd room

end DeltaCircuit.BooleanComplexity
