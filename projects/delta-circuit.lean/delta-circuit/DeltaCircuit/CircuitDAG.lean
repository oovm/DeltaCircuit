/-
# 通用电路 DAG

电路是一张以拓扑序编号的有向无环图：

* 线 `0, …, inputs - 1` 是输入线；
* 第 `i` 个门读取若干条较早的线，输出线编号为 `inputs + i`；
* `outputs` 指定哪些线的值作为电路输出。

门的种类只有两类：

* `transparent`：扰动响应只依赖输入扰动，不读取输入原值；
* `mixing`：扰动响应可以同时读取输入原值与输入扰动。

门标签描述其调用接口。真实变化由 `Gate.IsExact` 校验，资源限制由计算模型给出。
-/
import Mathlib.Data.Finset.Basic
import DeltaCircuit.Perturbation

namespace DeltaCircuit

/-- 门的透明/混合分类。 -/
inductive GateKind where
  | transparent
  | mixing
  deriving DecidableEq, Repr

/-- 透明门：`deltaEvaluate` 只接收扰动，并对扰动加法线性。 -/
structure TransparentGate (Value Delta : Type*)
    (specification : GateSpecification Value Delta) (arity : Nat) where
  evaluate : (Fin arity → Value) → Value
  deltaEvaluate : (Fin arity → Delta) → Delta
  deltaEvaluate_zero :
    deltaEvaluate (fun _ => specification.zeroDelta) = specification.zeroDelta
  deltaEvaluate_add : ∀ d₁ d₂ : Fin arity → Delta,
    deltaEvaluate (fun k => specification.addDelta (d₁ k) (d₂ k)) =
      specification.addDelta (deltaEvaluate d₁) (deltaEvaluate d₂)

/-- 混合门：`deltaEvaluate` 可以同时读取输入原值与输入扰动。 -/
structure MixingGate (Value Delta : Type*)
    (specification : GateSpecification Value Delta) (arity : Nat) where
  evaluate : (Fin arity → Value) → Value
  deltaEvaluate : (Fin arity → Value) → (Fin arity → Delta) → Delta

/-- 双线门：透明门与混合门之和。 -/
inductive Gate (Value Delta : Type*) (specification : GateSpecification Value Delta) where
  | transparent (arity : Nat) (gate : TransparentGate Value Delta specification arity)
  | mixing (arity : Nat) (gate : MixingGate Value Delta specification arity)

namespace Gate

variable {Value Delta : Type*} {specification : GateSpecification Value Delta}

/-- 门的输入元数。 -/
def arity : Gate Value Delta specification → Nat
  | .transparent arity _ => arity
  | .mixing arity _ => arity

/-- 门的值语义。 -/
def evaluate (gate : Gate Value Delta specification) : (Fin gate.arity → Value) → Value :=
  match gate with
  | .transparent _ inner => inner.evaluate
  | .mixing _ inner => inner.evaluate

/-- 门的扰动语义。透明门忽略 `values`。 -/
def deltaEvaluate (gate : Gate Value Delta specification) (values : Fin gate.arity → Value)
    (deltas : Fin gate.arity → Delta) : Delta :=
  match gate with
  | .transparent _ inner => inner.deltaEvaluate deltas
  | .mixing _ inner => inner.deltaEvaluate values deltas

/-- 门是否透明。 -/
def IsTransparent : Gate Value Delta specification → Prop
  | .transparent .. => True
  | .mixing .. => False

end Gate

/-- DAG 中的一个门节点。`sources_length` 保证源线个数与门元数一致。 -/
structure Node (Value Delta : Type*) (specification : GateSpecification Value Delta) where
  gate : Gate Value Delta specification
  sources : List Nat
  sources_length : sources.length = gate.arity

namespace Node

variable {Value Delta : Type*} {specification : GateSpecification Value Delta}

/-- 在值赋值 `assignment` 下计算该节点的输出。 -/
def evaluate (node : Node Value Delta specification) (assignment : Nat → Value) : Value :=
  node.gate.evaluate fun k =>
    assignment (node.sources.get (Fin.cast node.sources_length.symm k))

/-- 在值赋值 `valueAssignment` 与扰动赋值 `deltaAssignment` 下计算该节点的输出扰动。 -/
def deltaEvaluate (node : Node Value Delta specification)
    (valueAssignment : Nat → Value) (deltaAssignment : Nat → Delta) : Delta :=
  node.gate.deltaEvaluate
    (fun k => valueAssignment (node.sources.get (Fin.cast node.sources_length.symm k)))
    (fun k => deltaAssignment (node.sources.get (Fin.cast node.sources_length.symm k)))

/-- 节点是否透明。 -/
def IsTransparent (node : Node Value Delta specification) : Prop :=
  node.gate.IsTransparent

end Node

/-- 拓扑编号的通用电路 DAG。 -/
structure Circuit (Value Delta : Type*) (specification : GateSpecification Value Delta) where
  /-- 输入线个数。 -/
  inputs : Nat
  nodes : List (Node Value Delta specification)
  /-- 输出线编号。 -/
  outputs : List Nat
  /-- 每个源线都必须严格早于当前门的输出线。 -/
  wellFormed : ∀ (i : Fin nodes.length) (j : Nat),
    j ∈ (nodes.get i).sources → j < inputs + i.val
  /-- 输出线编号必须落在总线数范围内。 -/
  outputs_valid : ∀ j ∈ outputs, j < inputs + nodes.length

namespace Circuit

variable {Value Delta : Type*} {specification : GateSpecification Value Delta}

/-- 门数。 -/
def size (circuit : Circuit Value Delta specification) : Nat :=
  circuit.nodes.length

/-- 总线数：输入线 + 门输出线。 -/
def wireCount (circuit : Circuit Value Delta specification) : Nat :=
  circuit.inputs + circuit.nodes.length

/-- 线 `wire` 的扇出：有多少个门把它当作源线。 -/
def fanout (circuit : Circuit Value Delta specification) (wire : Nat) : Nat :=
  circuit.nodes.countP fun node => decide (wire ∈ node.sources)

/-- 逐门计算的层级：输入线为 0，门输出线为源线层级的最大值加一。 -/
def layers (circuit : Circuit Value Delta specification) : List Nat :=
  circuit.nodes.foldl
    (fun accumulator node =>
      let depth := node.sources.foldl
        (fun maximum source =>
          max maximum
            (if source < circuit.inputs then 0
             else (accumulator[source - circuit.inputs]?).getD 0)) 0
      accumulator ++ [depth + 1]) []

/-- 电路深度。 -/
def depth (circuit : Circuit Value Delta specification) : Nat :=
  circuit.layers.foldl max 0

/-- 值语义一致性：每条门输出线都等于对应门在源线赋值下的结果。 -/
def Consistent (circuit : Circuit Value Delta specification) (assignment : Nat → Value) : Prop :=
  ∀ i : Fin circuit.nodes.length,
    assignment (circuit.inputs + i.val) = (circuit.nodes.get i).evaluate assignment

/-- 双线语义一致性：每条门输出线同时携带值与扰动。 -/
def DualConsistent (circuit : Circuit Value Delta specification)
    (assignment : Nat → DualRail Value Delta) : Prop :=
  ∀ i : Fin circuit.nodes.length,
    assignment (circuit.inputs + i.val) =
      { value := (circuit.nodes.get i).evaluate fun j => (assignment j).value
        delta := (circuit.nodes.get i).deltaEvaluate
          (fun j => (assignment j).value) (fun j => (assignment j).delta) }

/-- 电路的值语义：存在一条与输入、输出和全部门一致的完整赋值。 -/
def Semantics (circuit : Circuit Value Delta specification)
    (x : Fin circuit.inputs → Value) (y : Fin circuit.outputs.length → Value) : Prop :=
  ∃ assignment : Nat → Value,
    (∀ i : Fin circuit.inputs, assignment i.val = x i) ∧
    (∀ i : Fin circuit.outputs.length, assignment (circuit.outputs.get i) = y i) ∧
    circuit.Consistent assignment

/-- `cut` 是一个透明割集：所有从割内取输入、把输出送到割外的门都是透明门。 -/
def TransparentCut (circuit : Circuit Value Delta specification) (cut : Finset Nat) : Prop :=
  ∀ i : Fin circuit.nodes.length,
    (∃ j ∈ (circuit.nodes.get i).sources, j ∈ cut) →
    circuit.inputs + i.val ∉ cut →
    (circuit.nodes.get i).IsTransparent

end Circuit

/-- 赋值 `assignment` 在割集 `cut` 上的扰动全为零。 -/
def DeltaZeroOn (specification : GateSpecification Value Delta)
    (assignment : Nat → Delta) (cut : Finset Nat) : Prop :=
  ∀ j ∈ cut, assignment j = specification.zeroDelta

end DeltaCircuit
