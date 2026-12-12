import DeltaCircuit.TransparentResponse
import DeltaCircuitBooleanComplexity.GateCorrectness

namespace DeltaCircuit.BooleanComplexity

variable (c : Circuit Bool Bool booleanSpecification) (port : Fin c.outputs.length)

/-- 通过真实值语义把指定端口接到目标布尔函数。 -/
def ComputesAt (f : (Fin c.inputs → Bool) → Bool) : Prop :=
  ∀ x y, c.Semantics x y → y port = f x

/-- 全透明精确电路的任一端口，其布尔差分与起点无关。 -/
theorem transparent_difference_independent
    (gates : c.IsExact booleanSpecification.perturbValue)
    (transparent : ∀ i : Fin c.nodes.length, (c.nodes.get i).IsTransparent)
    {f} (computes : ComputesAt c port f) (x x' d : Fin c.inputs → Bool) :
    (f (fun i => x i != d i) != f x) = (f (fun i => x' i != d i) != f x') := by
  have response (u : Fin c.inputs → Bool) {y dy} (run : DualCompiled c u d y dy) :
      (f (fun i => u i != d i) != f u) = dy port := by
    obtain ⟨base, changed⟩ := c.twoRunSound gates run
    change c.Semantics (fun i => u i != d i) (fun k => y k != dy k) at changed
    rw [← computes _ _ changed, ← computes _ _ base]
    change ((y port != dy port) != y port) = dy port
    cases y port <;> cases dy port <;> rfl
  obtain ⟨y, dy, left⟩ := c.exists_dualCompiled x d
  obtain ⟨y', dy', right⟩ := c.exists_dualCompiled x' d
  exact (response x left).trans ((congrFun (c.transparent_response_unique transparent left right) port).trans
    (response x' right).symm)

/-- 任意深度、任意扇出的全透明精确布尔电路都无法计算两个不同输入的 AND。 -/
theorem and_requires_mixing
    (gates : c.IsExact booleanSpecification.perturbValue) (i j : Fin c.inputs) (distinct : i ≠ j)
    (computes : ComputesAt c port (fun x => x i && x j)) :
    ∃ k : Fin c.nodes.length, ¬ (c.nodes.get k).IsTransparent := by
  by_contra! transparent
  have h := transparent_difference_independent c port gates transparent computes
    (fun _ => false) (fun k => decide (k = j)) (fun k => decide (k = i))
  simp [distinct, Ne.symm distinct] at h

end DeltaCircuit.BooleanComplexity
