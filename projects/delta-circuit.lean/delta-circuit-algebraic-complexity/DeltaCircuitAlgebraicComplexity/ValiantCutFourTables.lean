import DeltaCircuitAlgebraicComplexity.ValiantCutOriginModel

/-! A fixed alphabet suffices to test additivity.  Four tagged tables
turn a two-point restriction on each constituent into the same restriction
on a logarithmic mixture. The coefficients need not be positive. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Terminal

variable {K A B J : Type} [Field K] {d : ℕ} [Fintype A] [Fintype B]

def recode (e : A ≃ B) (f : Table d A K) : Table d B K :=
  fun y => f (fun i => e.symm (y i))

omit [Fintype B] in
theorem recode_restricts (e : A ≃ B) (f : Table d A K) : Restricts f (recode e f) := by
  classical
  refine ⟨fun _ a b => if a = e.symm b then 1 else 0, ?_⟩
  funext y
  unfold action recode
  rw [Finset.sum_eq_single (fun i => e.symm (y i))]
  · simp
  · intro x _ h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
  · simp

theorem TerminalWeights.recode_eq (F : TerminalWeights d K) (e : A ≃ B)
    (f : Table d A K) : F.val (recode e f) = F.val f := by
  refine le_antisymm (F.mono (recode_restricts e f)) ?_
  have h := F.mono (recode_restricts e.symm (recode e f))
  have back : recode e.symm (recode e f) = f := by funext y; simp [recode]
  rwa [back] at h

omit [Fintype A] [Fintype B] in
theorem recode_tag_ne (hd : 0 < d) (e : Bool × A ≃ B) {f : Table d A K}
    (hf : f ≠ 0) (g : Table d A K) : recode e (tagged f g) ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  have ne : (fun _ : Port d => false) ≠ (fun _ => true) :=
    fun h => Bool.false_ne_true (congrFun h (⟨0,hd⟩,false))
  intro h
  apply hx
  simpa [recode, tagged, block, ne] using congrFun h (fun i => e (false, x i))

namespace Cut
variable [Fintype J] (F : TerminalWeights d K) (G : J → TerminalWeights d K)
    (c : J → ℝ)

def Represents (B : Type) [Fintype B] : Prop :=
  ∀ f : Table d B K, f ≠ 0 → Real.log (F.val f) = ∑ j, c j * Real.log ((G j).val f)

theorem Represents.tag (h : Represents F G c B) (hd : 0 < d)
    (e : Bool × A ≃ B) {x : Table d A K} (hx : x ≠ 0) (y : Table d A K) :
    Real.log (F.val x + F.val y) = ∑ j, c j * Real.log ((G j).val x + (G j).val y) := by
  simpa only [TerminalWeights.recode_eq, TerminalWeights.add] using
    h _ (recode_tag_ne hd e hx y)

private theorem log_test {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    Real.log (x+1) + Real.log (x+q) = Real.log (x+x) + Real.log (1+q) ↔
      x = 1 ∨ x = q := by
  rw [← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity),
    Real.log_injOn_pos.eq_iff (by rw [Set.mem_Ioi]; positivity) (by rw [Set.mem_Ioi]; positivity),
    ← sub_eq_zero, show (x+1)*(x+q)-(x+x)*(1+q) = (x-1)*(x-q) by ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem Represents.four_tables (h : Represents F G c B) (hd : 0 < d)
    (e : Bool × A ≃ B) (W U D : Table d A K) (hw : W ≠ 0) (hu : U ≠ 0)
    {q : ℝ} (hq : 0 < q) (fu : F.val U = 1) (fd : F.val D = q)
    (gu : ∀ j, (G j).val U = 1) (gd : ∀ j, (G j).val D = q)
    (gw : ∀ j, (G j).val W = 1 ∨ (G j).val W = q) :
    F.val W = 1 ∨ F.val W = q := by
  have a := h.tag F G c hd e hw U
  have b := h.tag F G c hd e hw D
  have t := h.tag F G c hd e hw W
  have u := h.tag F G c hd e hu D
  simp only [fu, fd, gu, gd] at a b u
  apply (log_test hq (zero_lt_one.trans_le (F.one_le hd W hw))).mp
  rw [a, b, t, u, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add, ← mul_add]
  exact congrArg (c j * ·)
    ((log_test hq (zero_lt_one.trans_le ((G j).one_le hd W hw))).mpr (gw j))

end Cut
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
