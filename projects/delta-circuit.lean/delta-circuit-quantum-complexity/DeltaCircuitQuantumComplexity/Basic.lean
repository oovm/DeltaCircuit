/-
# 量子门

量子方向在复振幅上工作。Clifford 门是透明门：扰动按复线性传播；
T 门被标记为混合门：它是量子电路里相位扰动的主要分叉来源。

本文件先固定振幅语义与门的透明/混合分类；完整的振幅向量模型与
Gottesman–Knell 定理在 Phase 1 中补齐。
-/
import DeltaCircuit.CircuitDAG
import DeltaCircuit.DualRailCompiler
import DeltaCircuitAlgebraicComplexity.Basic
import Mathlib.Basic.Complex.Basic

namespace DeltaCircuit.QuantumComplexity

open DeltaCircuit
open DeltaCircuit.AlgebraicComplexity

/-- 复振幅上的双线语义：复用交换环上的加法扰动。 -/
def amplitudeSpecification : GateSpecification ℂ ℂ :=
  ringSpecification ℂ

/-- 相位门：透明门，`Δ(φ·a) = φ·Δa`。 -/
def phaseGate (phase : ℂ) : Gate ℂ ℂ amplitudeSpecification :=
  .transparent 1
    { evaluate := fun values => phase * values 0
      deltaEvaluate := fun deltas => phase * deltas 0
      deltaEvaluate_zero := by
        simp only [amplitudeSpecification, ringSpecification]
        simp
      deltaEvaluate_add := by
        intro d₁ d₂
        simp only [amplitudeSpecification, ringSpecification]
        rw [mul_add] }

/-- T 门的占位模型：混合门，扰动响应允许读取原振幅。 -/
def tGate (phase : ℂ) : Gate ℂ ℂ amplitudeSpecification :=
  .mixing 1
    { evaluate := fun values => phase * values 0
      deltaEvaluate := fun values deltas => phase * deltas 0 + values 0 * deltas 0 }

theorem phaseGate_transparent (phase : ℂ) : (phaseGate phase).IsTransparent := by
  simp [phaseGate, Gate.IsTransparent]

theorem tGate_not_transparent (phase : ℂ) : ¬ (tGate phase).IsTransparent := by
  simp [tGate, Gate.IsTransparent]

end DeltaCircuit.QuantumComplexity
