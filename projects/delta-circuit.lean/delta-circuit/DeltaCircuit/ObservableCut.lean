import DeltaCircuit.ExactResponse
import DeltaCircuit.Distinguishability

namespace DeltaCircuit.Circuit

variable {Value Delta : Type*} {specification : GateSpecification Value Delta}
variable {c : Circuit Value Delta specification} {boundary : Set Nat}

/-- 判断对语义等价的代表元不敏感时，门才能在相应商空间上使用。 -/
def _root_.DeltaCircuit.Gate.RespectsObservation (g : Gate Value Delta specification) : Prop :=
  ∀ a b, (∀ k, specification.semanticEquivalence (a k) (b k)) →
    specification.semanticEquivalence (g.evaluate a) (g.evaluate b)

/-- 线的值可完全从边界计算。每个入边都须递归覆盖，包括有扇出的旁路。 -/
inductive CoveredBy (c : Circuit Value Delta specification) (boundary : Set Nat) : Nat → Prop
  | boundary {wire} : wire ∈ boundary → CoveredBy c boundary wire
  | gate (i : Fin c.nodes.length)
      (sources : ∀ w ∈ (c.nodes.get i).sources, CoveredBy c boundary w) :
      CoveredBy c boundary (c.inputs + i.val)

theorem coveredBy_inputs (c : Circuit Value Delta specification) (wire : Nat)
    (valid : wire < c.inputs + c.nodes.length) : CoveredBy c {w | w < c.inputs} wire := by
  induction wire using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hi : w < c.inputs
    · exact .boundary hi
    let i : Fin c.nodes.length := ⟨w - c.inputs, by omega⟩
    have atWire : c.inputs + i.val = w := by dsimp [i]; omega
    rw [← atWire]
    apply CoveredBy.gate i
    intro j hj
    have earlier := c.wellFormed i j hj
    exact ih j (earlier.trans_le atWire.le) (by omega)

/-- 两次真实执行在边界上一致，则任何被覆盖的线取值相同，适用于任意确定门。 -/
theorem CoveredBy.agree {a b : Nat → Value} (left : c.Consistent a) (right : c.Consistent b)
    (same : ∀ w ∈ boundary, a w = b w) {wire : Nat} (covered : CoveredBy c boundary wire) :
    a wire = b wire := by
  induction covered with
  | boundary h => exact same _ h
  | gate i _ ih =>
    rw [left i, right i]
    apply congrArg (c.nodes.get i).gate.evaluate
    funext k
    exact ih _ (List.get_mem ..)

/-- 同一割论证也可逐门传播模型自己的观测等价。 -/
theorem CoveredBy.observationally_agree
    (gates : ∀ i : Fin c.nodes.length, (c.nodes.get i).gate.RespectsObservation)
    {a b : Nat → Value} (left : c.Consistent a) (right : c.Consistent b)
    (same : ∀ w ∈ boundary, specification.semanticEquivalence (a w) (b w))
    {wire : Nat} (covered : CoveredBy c boundary wire) : specification.semanticEquivalence (a wire) (b wire) := by
  induction covered with
  | boundary h => exact same _ h
  | gate i _ ih =>
    rw [left i, right i]
    exact gates i _ _ (fun k => ih _ (List.get_mem ..))

/-- 若相同状态在相同后续输入下固定全部边界值，则被覆盖的输出确实通过此状态因子化。 -/
theorem CoveredBy.factorsThrough {wire : Nat} (covered : CoveredBy c boundary wire)
    {Input State Context : Type*} (state : Input → State) (run : Input → Context → Nat → Value)
    (consistent : ∀ a z, c.Consistent (run a z))
    (boundaryState : ∀ a b, state a = state b → ∀ z w, w ∈ boundary → run a z w = run b z w) :
    FactorsThrough (fun a z => run a z wire) state := by
  letI : Nonempty Value := ⟨specification.zeroValue⟩
  apply factorsThrough_of_fibers
  intro a b collision
  funext z
  exact covered.agree (consistent a z) (consistent b z) (boundaryState a b collision z)

end DeltaCircuit.Circuit
