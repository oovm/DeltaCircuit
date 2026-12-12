import DeltaCircuit.DualRailCompiler

namespace DeltaCircuit

/-- 改变量的意义由它产生的第二个值决定。输入与输出可采用不同的表示。 -/
def ExactResponse (changeX : X → DX → X) (changeY : Y → DY → Y)
    (f : X → Y) (response : X → DX → DY) : Prop :=
  ∀ x dx, changeY (f x) (response x dx) = f (changeX x dx)

/-- 有限变化的链式律，无需取极限、线性化或假定改变量唯一。 -/
theorem ExactResponse.comp {changeX : X → DX → X} {changeY : Y → DY → Y}
    {changeZ : Z → DZ → Z} {f : X → Y} {g : Y → Z}
    {df : X → DX → DY} {dg : Y → DY → DZ}
    (hg : ExactResponse changeY changeZ g dg) (hf : ExactResponse changeX changeY f df) :
    ExactResponse changeX changeZ (g ∘ f) (fun x dx => dg (f x) (df x dx)) := by
  intro x dx
  exact (hg (f x) (df x dx)).trans (congrArg g (hf x dx))

/-- 通用表示直接保存第二次运行的值，任何确定性映射都具有精确响应。 -/
theorem replacement_exact (f : X → Y) :
    ExactResponse (fun _ x' => x') (fun _ y' => y') f (fun _ x' => f x') :=
  fun _ _ => rfl

variable {Value Delta : Type*} {specification : GateSpecification Value Delta}

/-- 重建应尊重值的语义等价、解释零改变量，并覆盖本问题允许比较的实际输入对。 -/
structure ChangeRepresentation (specification : GateSpecification Value Delta)
    (allowed : Value → Value → Prop) (change : Value → Delta → Value) : Prop where
  zero : ∀ x, change x specification.zeroDelta = x
  congruent : ∀ {x y}, specification.semanticEquivalence x y →
    ∀ d, specification.semanticEquivalence (change x d) (change y d)
  covers : ∀ x x', allowed x x' → ∃ d, change x d = x'

/-- 原始门须满足局部交换方块，才能作为指定扰动表示下的精确门使用。 -/
def Gate.IsExact (gate : Gate Value Delta specification) (change : Value → Delta → Value) : Prop :=
  ExactResponse (fun x dx k => change (x k) (dx k)) change gate.evaluate gate.deltaEvaluate

/-- 所有节点均给出精确响应的电路。 -/
def Circuit.IsExact (circuit : Circuit Value Delta specification)
    (change : Value → Delta → Value) : Prop :=
  ∀ i : Fin circuit.nodes.length, (circuit.nodes.get i).gate.IsExact change

/-- 双轨赋值既给出原始执行，又逐线重建第二次真实执行。 -/
theorem Circuit.twoRunSound (circuit : Circuit Value Delta specification)
    {change : Value → Delta → Value} (exactGates : circuit.IsExact change)
    {x dx y dy} (compiled : DualCompiled circuit x dx y dy) :
    circuit.Semantics x y ∧
      circuit.Semantics (fun i => change (x i) (dx i)) (fun i => change (y i) (dy i)) := by
  refine ⟨valueProjectionSound circuit x dx y dy compiled, ?_⟩
  obtain ⟨assignment, inputs, outputs, equations⟩ := compiled
  let second := fun (r : DualRail Value Delta) => change r.value r.delta
  refine ⟨fun w => second (assignment w), fun i => congrArg second (inputs i),
    fun i => congrArg second (outputs i), ?_⟩
  intro i
  calc
    second (assignment (circuit.inputs + i.val)) =
        change
          ((circuit.nodes.get i).evaluate fun j => (assignment j).value)
          ((circuit.nodes.get i).deltaEvaluate
            (fun j => (assignment j).value) (fun j => (assignment j).delta)) := by
      rw [equations i]
    _ = (circuit.nodes.get i).evaluate
        (fun j => second (assignment j)) :=
      exactGates i
        (fun j => (assignment ((circuit.nodes.get i).sources.get
          (Fin.cast (circuit.nodes.get i).sources_length.symm j))).value)
        (fun j => (assignment ((circuit.nodes.get i).sources.get
          (Fin.cast (circuit.nodes.get i).sources_length.symm j))).delta)

/-- 按源线严格早于输出线的条件递归，构造双轨执行的完整赋值。 -/
private def Circuit.runWire (c : Circuit Value Delta specification)
    (input : Fin c.inputs → DualRail Value Delta) (wire : Nat) : DualRail Value Delta :=
  if hi : wire < c.inputs then input ⟨wire, hi⟩
  else if hg : wire - c.inputs < c.nodes.length then
    let i : Fin c.nodes.length := ⟨wire - c.inputs, hg⟩
    let node := c.nodes.get i
    let arg := fun (k : Fin node.gate.arity) =>
      let j := node.sources.get (Fin.cast node.sources_length.symm k)
      have earlier := c.wellFormed i j (List.get_mem ..)
      have : j < wire := by dsimp [i] at earlier; omega
      c.runWire input j
    ⟨node.gate.evaluate (fun k => (arg k).value),
      node.gate.deltaEvaluate (fun k => (arg k).value) (fun k => (arg k).delta)⟩
  else ⟨specification.zeroValue, specification.zeroDelta⟩
termination_by wire

/-- 对每组输入和扰动均有双轨执行；由此两次执行定理对所有输入有内容。 -/
theorem Circuit.exists_dualCompiled (c : Circuit Value Delta specification)
    (x : Fin c.inputs → Value) (dx : Fin c.inputs → Delta) :
    ∃ y dy, DualCompiled c x dx y dy := by
  let input := fun i => (⟨x i, dx i⟩ : DualRail Value Delta)
  let out := fun i => c.runWire input (c.outputs.get i)
  refine ⟨fun i => (out i).value, fun i => (out i).delta, c.runWire input, ?_,
    fun _ => rfl, ?_⟩
  · intro i
    rw [Circuit.runWire, dite_eq_left i.isLt]
  · intro i
    conv_lhs => rw [Circuit.runWire]
    have past : ¬ c.inputs + i.val < c.inputs := by omega
    have valid : c.inputs + i.val - c.inputs < c.nodes.length := by omega
    rw [dite_eq_right past, dite_eq_left valid]
    have idx : (⟨c.inputs + i.val - c.inputs, valid⟩ : Fin c.nodes.length) = i :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    let atNode := fun (j : Fin c.nodes.length) =>
      let node := c.nodes.get j
      let wire := c.runWire input
      (⟨node.evaluate (fun w => (wire w).value),
        node.deltaEvaluate (fun w => (wire w).value) (fun w => (wire w).delta)⟩ :
        DualRail Value Delta)
    exact congrArg atNode idx

/-- 对每对实际允许的输入，选择可表示它们的扰动，并得到与两次执行同时相容的输出。 -/
theorem Circuit.realize_allowed_pair (c : Circuit Value Delta specification)
    {allowed : Value → Value → Prop} {change : Value → Delta → Value}
    (representation : ChangeRepresentation specification allowed change) (gates : c.IsExact change)
    (x x' : Fin c.inputs → Value) (permitted : ∀ i, allowed (x i) (x' i)) :
    ∃ dx y dy, (∀ i, change (x i) (dx i) = x' i) ∧ DualCompiled c x dx y dy ∧
      c.Semantics x y ∧ c.Semantics x' (fun i => change (y i) (dy i)) := by
  choose dx reconstruct using fun i => representation.covers (x i) (x' i) (permitted i)
  obtain ⟨y, dy, run⟩ := c.exists_dualCompiled x dx
  obtain ⟨original, shifted⟩ := c.twoRunSound gates run
  exact ⟨dx, y, dy, reconstruct, run, original, (funext reconstruct) ▸ shifted⟩

end DeltaCircuit
