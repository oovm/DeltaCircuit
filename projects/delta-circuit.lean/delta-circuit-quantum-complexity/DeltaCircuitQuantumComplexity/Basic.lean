/-
# 量子门

在复振幅的加法扰动下，固定相位乘法的真实响应是复线性的。
这里处理一个振幅分量。稳定子态的表示成本是另一种观测。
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

/-- 对 T 的非平凡振幅分量乘给定相位；另一分量在实际单量子位门中保持原值。 -/
def tGate (phase : ℂ) : Gate ℂ ℂ amplitudeSpecification :=
  phaseGate phase

theorem phaseGate_transparent (phase : ℂ) : (phaseGate phase).IsTransparent := by
  simp [phaseGate, Gate.IsTransparent]

theorem tGate_transparent (phase : ℂ) : (tGate phase).IsTransparent :=
  phaseGate_transparent phase

theorem phaseGate_exact (phase : ℂ) : (phaseGate phase).IsExact (· + ·) := by
  intro v d
  change Fin 1 → ℂ at v d
  exact (mul_add phase (v 0) (d 0)).symm

end DeltaCircuit.QuantumComplexity
