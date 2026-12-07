/-
# MOD₃ 的三态碰撞障碍

本文件证明门消除归纳所需的局部事实。把两个输入位置记为 `a, b`，
其余输入构成尾部。三个状态

`(false, false), (false, true), (true, true)`

分别给输入重量增加 `0, 1, 2`。对每一对不同状态，总能选择一个尾部，
使它们的 MOD₃ 输出不同。

如果两个变量对整个电路的影响只经过一个布尔门 `g`，三个状态中必有两个
让 `g` 输出相同。选择能区分这一对状态的尾部，就与下游电路输出相同矛盾。
-/
import DeltaCircuitBooleanComplexity.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases

namespace DeltaCircuit.BooleanComplexity

/-- 布尔输入中 `true` 的个数。 -/
def inputWeight {inputCount : Nat} (values : Fin inputCount → Bool) : Nat :=
  Finset.sum Finset.univ fun index : Fin inputCount =>
    if values index then 1 else 0

/-- MOD₃ 的布尔判定。`residue` 使用 `Fin 3`，自动保证小于 3。 -/
def modThree {inputCount : Nat} (residue : Fin 3)
    (values : Fin inputCount → Bool) : Bool :=
  decide (inputWeight values % 3 = residue.val)

/-- 前两个变量取 `a, b`，其余变量取 `tail`。 -/
def pairValues {tailCount : Nat} (a b : Bool) (tail : Fin tailCount → Bool) :
    Fin (tailCount + 2) → Bool :=
  Fin.cases a (Fin.cases b tail)

@[simp] theorem inputWeight_pairValues {tailCount : Nat}
    (a b : Bool) (tail : Fin tailCount → Bool) :
    inputWeight (pairValues a b tail) =
      (if a then 1 else 0) + (if b then 1 else 0) + inputWeight tail := by
  unfold inputWeight pairValues
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  change (if a then 1 else 0) + ((if b then 1 else 0) + inputWeight tail) = _
  unfold inputWeight
  rw [add_assoc]

/-- 只把第一个尾部位置设为 `bit`，其余位置为 `false`。 -/
def oneBitTail (tailCount : Nat) (bit : Bool) : Fin tailCount → Bool :=
  fun index => bit && index.val = 0

theorem inputWeight_oneBitTail {tailCount : Nat} (positive : 0 < tailCount)
    (bit : Bool) : inputWeight (oneBitTail tailCount bit) = if bit then 1 else 0 := by
  cases bit with
  | false => simp [inputWeight, oneBitTail]
  | true =>
      let zeroIndex : Fin tailCount := ⟨0, positive⟩
      unfold inputWeight oneBitTail
      simp only [Bool.true_and]
      rw [Finset.sum_eq_single zeroIndex]
      · simp [zeroIndex]
      · intro index _ indexDifferent
        have indexValueDifferent : index.val ≠ 0 := by
          intro zeroValue
          apply indexDifferent
          apply Fin.ext
          exact zeroValue
        simp [indexValueDifferent]
      · intro missing
        exact absurd (Finset.mem_univ zeroIndex) missing

/-- `00` 与 `01` 可以由某个尾部区分。 -/
theorem exists_tail_modThree_pair_00_01 {tailCount : Nat} (positive : 0 < tailCount)
    (residue : Fin 3) :
    ∃ tail : Fin tailCount → Bool,
      modThree residue (pairValues false false tail) ≠
        modThree residue (pairValues false true tail) := by
  obtain ⟨value, bound⟩ := residue
  interval_cases value
  · refine ⟨oneBitTail tailCount false, ?_⟩
    norm_num [modThree, inputWeight_pairValues, inputWeight_oneBitTail positive]
  · refine ⟨oneBitTail tailCount false, ?_⟩
    norm_num [modThree, inputWeight_pairValues, inputWeight_oneBitTail positive]
  · refine ⟨oneBitTail tailCount true, ?_⟩
    norm_num [modThree, inputWeight_pairValues, inputWeight_oneBitTail positive]

/-- `00` 与 `11` 可以由某个尾部区分。 -/
theorem exists_tail_modThree_pair_00_11 {tailCount : Nat} (positive : 0 < tailCount)
    (residue : Fin 3) :
    ∃ tail : Fin tailCount → Bool,
      modThree residue (pairValues false false tail) ≠
        modThree residue (pairValues true true tail) := by
  obtain ⟨value, bound⟩ := residue
  interval_cases value
  · refine ⟨oneBitTail tailCount false, ?_⟩
    norm_num [modThree, inputWeight_pairValues, inputWeight_oneBitTail positive]
  · refine ⟨oneBitTail tailCount true, ?_⟩
    norm_num [modThree, inputWeight_pairValues, inputWeight_oneBitTail positive]
  · refine ⟨oneBitTail tailCount false, ?_⟩
    norm_num [modThree, inputWeight_pairValues, inputWeight_oneBitTail positive]

/-- `01` 与 `11` 可以由某个尾部区分。 -/
theorem exists_tail_modThree_pair_01_11 {tailCount : Nat} (positive : 0 < tailCount)
    (residue : Fin 3) :
    ∃ tail : Fin tailCount → Bool,
      modThree residue (pairValues false true tail) ≠
        modThree residue (pairValues true true tail) := by
  obtain ⟨value, bound⟩ := residue
  interval_cases value
  · refine ⟨oneBitTail tailCount true, ?_⟩
    norm_num [modThree, inputWeight_pairValues, inputWeight_oneBitTail positive]
  · refine ⟨oneBitTail tailCount false, ?_⟩
    norm_num [modThree, inputWeight_pairValues, inputWeight_oneBitTail positive]
  · refine ⟨oneBitTail tailCount false, ?_⟩
    norm_num [modThree, inputWeight_pairValues, inputWeight_oneBitTail positive]

/--
单比特 factorization 不可能计算 MOD₃。

`gateOutput` 是两个输入唯一能影响下游电路的比特，`downstream` 是其余电路。
假设对所有尾部都成立；门碰撞后选择能区分该碰撞状态的尾部。
-/
theorem modThree_no_single_bit_factorization {tailCount : Nat}
    (positive : 0 < tailCount) (residue : Fin 3)
    (gateOutput : Bool × Bool → Bool) (downstream : Bool → Bool) :
    ¬ ∀ (tail : Fin tailCount → Bool) (a b : Bool),
      modThree residue (pairValues a b tail) = downstream (gateOutput (a, b)) := by
  intro factorized
  have equalOutputs {tail : Fin tailCount → Bool} {a b c d : Bool}
      (sameGate : gateOutput (a, b) = gateOutput (c, d)) :
      modThree residue (pairValues a b tail) =
        modThree residue (pairValues c d tail) := by
    rw [factorized tail a b, factorized tail c d, sameGate]
  by_cases zeroOne : gateOutput (false, false) = gateOutput (false, true)
  · obtain ⟨tail, different⟩ := exists_tail_modThree_pair_00_01 positive residue
    exact different (equalOutputs zeroOne)
  · by_cases zeroTwo : gateOutput (false, false) = gateOutput (true, true)
    · obtain ⟨tail, different⟩ := exists_tail_modThree_pair_00_11 positive residue
      exact different (equalOutputs zeroTwo)
    · have oneTwo : gateOutput (false, true) = gateOutput (true, true) := by
        cases first : gateOutput (false, false) <;>
          cases second : gateOutput (false, true) <;>
          cases third : gateOutput (true, true) <;> simp_all
      obtain ⟨tail, different⟩ := exists_tail_modThree_pair_01_11 positive residue
      exact different (equalOutputs oneTwo)

/-- 固定重量 `w` 后，MOD₃ 剩余类需要平移的量。 -/
def shiftedResidue (residue : Fin 3) (weight : Nat) : Fin 3 :=
  ⟨(residue.val + 3 - weight % 3) % 3,
    Nat.mod_lt _ (by decide : 0 < 3)⟩

/-- 固定两个输入后，MOD₃ 归约为尾部重量的平移剩余类。 -/
theorem modThree_pairValues_fixed (residue : Fin 3) (a b : Bool)
    (tail : Fin tailCount → Bool) :
    modThree residue (pairValues a b tail) =
      modThree (shiftedResidue residue
        ((if a then 1 else 0) + (if b then 1 else 0))) tail := by
  apply decide_eq_decide.mpr
  simp only [inputWeight_pairValues]
  let weight := (if a then 1 else 0) + (if b then 1 else 0)
  let tailWeight := inputWeight tail
  have weightModBound := Nat.mod_lt weight (by decide : 0 < 3)
  have residueBound := residue.isLt
  have weightModIdentity : (weight + tailWeight) % 3 =
      (weight % 3 + tailWeight % 3) % 3 := by
    exact Nat.add_mod weight tailWeight 3
  constructor
  · intro totalResidue
    have totalResidue' : (weight + tailWeight) % 3 = residue.val := by
      simpa [weight, tailWeight, Nat.add_comm] using totalResidue
    have tailModBound := Nat.mod_lt tailWeight (by decide : 0 < 3)
    change tailWeight % 3 = (residue.val + 3 - weight % 3) % 3
    rw [← totalResidue', weightModIdentity]
    omega
  · intro tailResidue
    have tailValue : tailWeight % 3 =
        (residue.val + 3 - weight % 3) % 3 := tailResidue
    have totalResidue : (weight + tailWeight) % 3 = residue.val := by
      rw [weightModIdentity, tailValue]
      have weightBound := weightModBound
      have residueBound := residueBound
      omega
    simpa [weight, tailWeight, Nat.add_comm] using totalResidue

end DeltaCircuit.BooleanComplexity