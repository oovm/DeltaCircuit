/-
# 布尔门的真实扰动一致性

`Basic.lean` 给出的 `deltaEvaluate` 不是任意的导数占位符。
本文件逐门证明它等于布尔立方体上的真实差分：

`Δ_t f(x) = f(x ⊕ t) ⊕ f(x)`。

这些恒等式是后续把具体电路接入透明屏障与撞车引理的语义验收条件。
-/
import DeltaCircuitBooleanComplexity.Basic
import DeltaCircuit.ExactResponse

namespace DeltaCircuit.BooleanComplexity

/-- NOT 的真实差分等于输入差分。 -/
theorem not_perturbation (x dx : Bool) :
    ((!(x != dx)) != (!x)) = dx := by
  cases x <;> cases dx <;> rfl

/-- XOR 的真实差分是两个输入差分的 XOR。 -/
theorem xor_perturbation (x y dx dy : Bool) :
    (((x != dx) != (y != dy)) != (x != y)) = (dx != dy) := by
  cases x <;> cases y <;> cases dx <;> cases dy <;> rfl

/-- AND 的真实差分等于 `x·dy ⊕ y·dx ⊕ dx·dy`。 -/
theorem and_perturbation (x y dx dy : Bool) :
    (((x != dx) && (y != dy)) != (x && y)) =
      (((x && dy) != (y && dx)) != (dx && dy)) := by
  cases x <;> cases y <;> cases dx <;> cases dy <;> rfl

/-- `notGate` 的双线扰动与真实输入翻转一致。 -/
theorem notGate_deltaEvaluate_correct (values deltas : Fin 1 → Bool) :
    notGate.deltaEvaluate values deltas =
      ((!(values 0 != deltas 0)) != (!(values 0))) := by
  simp only [notGate, Gate.deltaEvaluate]
  exact (not_perturbation (values 0) (deltas 0)).symm

/-- `xorGate` 的双线扰动与真实输入翻转一致。 -/
theorem xorGate_deltaEvaluate_correct (values deltas : Fin 2 → Bool) :
    xorGate.deltaEvaluate values deltas =
      (((values 0 != deltas 0) != (values 1 != deltas 1)) !=
        (values 0 != values 1)) := by
  simp only [xorGate, Gate.deltaEvaluate]
  exact (xor_perturbation (values 0) (values 1) (deltas 0) (deltas 1)).symm

/-- `andGate` 的双线扰动与真实输入翻转一致。 -/
theorem andGate_deltaEvaluate_correct (values deltas : Fin 2 → Bool) :
    andGate.deltaEvaluate values deltas =
      (((values 0 != deltas 0) && (values 1 != deltas 1)) !=
        (values 0 && values 1)) := by
  simp only [andGate, Gate.deltaEvaluate]
  exact (and_perturbation (values 0) (values 1) (deltas 0) (deltas 1)).symm

private theorem recover_changed_bit (before after : Bool) :
    (before != (after != before)) = after := by cases before <;> cases after <;> rfl

theorem boolean_changes_complete :
    ChangeRepresentation booleanSpecification (fun _ _ => True) booleanSpecification.perturbValue where
  zero x := booleanSpecification.perturbValue_zero x
  congruent h d := congrArg (fun x => booleanSpecification.perturbValue x d) h
  covers x y _ := ⟨y != x, recover_changed_bit x y⟩

theorem notGate_exact : notGate.IsExact booleanSpecification.perturbValue := by
  intro v d
  exact (congrArg (booleanSpecification.perturbValue (notGate.evaluate v))
    (notGate_deltaEvaluate_correct v d)).trans (recover_changed_bit _ _)

theorem xorGate_exact : xorGate.IsExact booleanSpecification.perturbValue := by
  intro v d
  exact (congrArg (booleanSpecification.perturbValue (xorGate.evaluate v))
    (xorGate_deltaEvaluate_correct v d)).trans (recover_changed_bit _ _)

theorem andGate_exact : andGate.IsExact booleanSpecification.perturbValue := by
  intro v d
  exact (congrArg (booleanSpecification.perturbValue (andGate.evaluate v))
    (andGate_deltaEvaluate_correct v d)).trans (recover_changed_bit _ _)

end DeltaCircuit.BooleanComplexity
