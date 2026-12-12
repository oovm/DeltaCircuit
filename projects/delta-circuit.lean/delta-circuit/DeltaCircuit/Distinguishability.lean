import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

namespace DeltaCircuit

variable {Input Context Output State : Type*}

/-- 每步预算限制读数的增量，归纳得出整个程序的资源上界。
    状态可包含 DAG 中全部已算出的线，从而保留共享和扇出。 -/
theorem observable_le_cost {Op : Type*} (step : State → Op → State) (readout : State → Nat)
    (charge : Op → Nat) (localBound : ∀ s op, readout (step s op) ≤ readout s + charge op)
    (program : List Op) (initial : State) :
    readout (program.foldl step initial) ≤ readout initial + (program.map charge).sum := by
  induction program generalizing initial with
  | nil => simp
  | cons op rest ih =>
    have tailBound := ih (step initial op)
    have headBound := localBound initial op
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    omega

/-- 约定 a ≤ b 表示用 b 可以实现 a。所有单调的是非检验恰好刻画此预序。 -/
theorem simulation_iff_monotone_tests {Model : Type*} [Preorder Model] (a b : Model) :
    a ≤ b ↔ ∀ test : Model → Prop, Monotone test → test a → test b := by
  constructor
  · exact fun h _ mono ha => mono h ha
  · intro tests
    exact tests (fun x => a ≤ x) (fun _ _ h ha => ha.trans h) le_rfl

/-- 接口之后仍允许选择上下文 z。正确性要求同一状态在各上下文中给出正确观测。 -/
def FactorsThrough (task : Input → Context → Output) (encode : Input → State) : Prop :=
  ∃ observe : State → Context → Output, ∀ a z, observe (encode a) z = task a z

/-- 输出处的任何区分实验都可沿合法后处理拉回时，后处理无法创造可区分性。
    例如 separated 可取两个接受概率之差超过阈值。 -/
theorem distinguishable_before {A B O : Type*}
    {before : Set (A → O)} {after : Set (B → O)} (process : A → B)
    (pullback : ∀ test ∈ after, test ∘ process ∈ before) (separated : O → O → Prop) (a b : A)
    (witness : ∃ test ∈ after, separated (test (process a)) (test (process b))) :
    ∃ test ∈ before, separated (test a) (test b) := by
  obtain ⟨test, allowed, apart⟩ := witness
  exact ⟨test ∘ process, pullback test allowed, apart⟩

/-- 可达状态的观测由前缀决定且无碰撞矛盾时，构造其后续解码器。 -/
theorem factorsThrough_of_fibers [Nonempty Output] {task : Input → Context → Output}
    {encode : Input → State} (compatible : ∀ a b, encode a = encode b → task a = task b) :
    FactorsThrough task encode := by
  classical
  refine ⟨fun s z => if h : ∃ a, encode a = s then task h.choose z
      else Classical.choice inferInstance, ?_⟩
  intro a z
  have h : ∃ b, encode b = encode a := ⟨a, rfl⟩
  dsimp only []
  rw [dite_eq_left h, compatible _ _ h.choose_spec]

theorem FactorsThrough.responses_eq {task : Input → Context → Output} {encode : Input → State}
    (factor : FactorsThrough task encode) {a b : Input} (collision : encode a = encode b) :
    task a = task b := by
  obtain ⟨observe, correct⟩ := factor
  funext z
  rw [← correct a z, ← correct b z, collision]

/-- 达到过的后续响应函数，恰好构成无计算成本限制下的最小充分状态空间。 -/
abbrev Residuals (task : Input → Context → Output) := ↥(Set.range task)

theorem residual_factor (task : Input → Context → Output) :
    FactorsThrough task (fun a => (⟨task a, a, rfl⟩ : Residuals task)) :=
  ⟨fun response => response.val, fun _ _ => rfl⟩

/-- 任一正确接口都能区分所有不同的后续响应。 -/
noncomputable def FactorsThrough.residualEmbedding {task : Input → Context → Output}
    {encode : Input → State} (factor : FactorsThrough task encode) :
    Residuals task ↪ State where
  toFun r := encode r.property.choose
  inj' := by
    intro r s h
    apply Subtype.ext
    exact r.property.choose_spec.symm.trans ((factor.responses_eq h).trans s.property.choose_spec)

/-- 有限、确定、精确、单向传递时，状态数预算充足是可实现的充要条件。 -/
theorem finite_interface_iff (task : Input → Context → Output) [Fintype (Residuals task)]
    [Nonempty Output] (budget : Nat) :
    (∃ encode : Input → Fin budget, FactorsThrough task encode) ↔
      Fintype.card (Residuals task) ≤ budget := by
  classical
  constructor
  · rintro ⟨encode, factor⟩
    simpa using Fintype.card_le_of_injective _ factor.residualEmbedding.injective
  · intro enough
    let pack : Residuals task ↪ Fin budget :=
      (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb enough)
    refine ⟨fun a => pack ⟨task a, a, rfl⟩,
      fun s z => if h : ∃ r, pack r = s then h.choose.val z else Classical.choice inferInstance, ?_⟩
    intro a z
    let r : Residuals task := ⟨task a, a, rfl⟩
    have h : ∃ r', pack r' = pack r := ⟨r, rfl⟩
    dsimp only []
    rw [dite_eq_left h, pack.injective h.choose_spec]

/-- 若目标任务区分任意两种输入，则中间状态编码必须单射。 -/
theorem FactorsThrough.injective_of_separating {task : Input → Context → Output}
    {encode : Input → State} (factor : FactorsThrough task encode)
    (separates : Function.Injective task) : Function.Injective encode :=
  fun _ _ collision => separates (factor.responses_eq collision)

/-- 相等性任务总能用一个后续输入区分两个不同前缀。 -/
theorem equality_responses_injective (Input : Type*) [DecidableEq Input] :
    Function.Injective (fun (a z : Input) => decide (a = z)) := by
  intro a b h
  have hz := congrFun h b
  simpa using hz

end DeltaCircuit
