import DeltaCircuit.ObservableCut

namespace DeltaCircuit

variable {Value Delta : Type*} {specification : GateSpecification Value Delta}

private theorem Gate.transparent_response_eq (g : Gate Value Delta specification)
    (transparent : g.IsTransparent) (x x' : Fin g.arity → Value) (d d' : Fin g.arity → Delta)
    (same : ∀ k, d k = d' k) : g.deltaEvaluate x d = g.deltaEvaluate x' d' := by
  cases g with
  | transparent _ _ => exact congrArg _ (funext same)
  | mixing _ _ => cases transparent

/-- 全透明电路在两个不同基点接受相同输入改变量时，整组输出改变量相同。 -/
theorem Circuit.transparent_response_unique (c : Circuit Value Delta specification)
    (transparent : ∀ i : Fin c.nodes.length, (c.nodes.get i).IsTransparent)
    {x x' dx y y' dy dy'} (left : DualCompiled c x dx y dy)
    (right : DualCompiled c x' dx y' dy') : dy = dy' := by
  obtain ⟨a, ia, oa, ca⟩ := left
  obtain ⟨b, ib, ob, cb⟩ := right
  have agree (w : Nat) (covered : c.CoveredBy {j | j < c.inputs} w) : (a w).delta = (b w).delta := by
    induction covered with
    | boundary h =>
      let j : Fin c.inputs := ⟨_, h⟩
      exact (congrArg DualRail.delta (ia j)).trans (congrArg DualRail.delta (ib j)).symm
    | gate i _ ih =>
      rw [ca i, cb i]
      apply Gate.transparent_response_eq _ (transparent i)
      exact fun k => ih _ (List.get_mem ..)
  funext k
  have h := agree (c.outputs.get k) (c.coveredBy_inputs _ (c.outputs_valid _ (List.get_mem c.outputs k)))
  exact (congrArg DualRail.delta (oa k)).symm.trans (h.trans (congrArg DualRail.delta (ob k)))

end DeltaCircuit
