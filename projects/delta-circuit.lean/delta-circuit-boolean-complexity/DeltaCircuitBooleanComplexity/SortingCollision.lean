/-
# 比较网络的撞车下界

比较网络是一列比较器：每个比较器读取两根线，把较小值放到左线、较大值放到右线。
若右值严格小于左值就交换，否则不动；每次比较的交换结果给出一个比特。

固定输入排列后，执行路径由这串交换比特唯一决定；交换比特序列又通过
换位复合给出一个位置置换 `π`，最终第 `k` 根线保存 `input (π k)`。
若网络对所有排列都正确排序，则排序位置置换唯一（等于输入排列的逆），
于是不同输入排列必须产生不同的交换比特序列。

长度为 `m` 的比特序列至多 `2^m` 个，因此 `n! ≤ 2^m`：
任何比较排序网络至少需要 `log₂(n!)` 个比较器。这是与比较树下界
（`SortingLowerBound.lean`）互补的非自适应撞车计数。
-/
import Mathlib.Data.Fintype.BigOperators
import DeltaCircuitBooleanComplexity.SortingLowerBound

namespace DeltaCircuit.BooleanComplexity

/-- 比较网络中的一个比较器：读取两根线的位置。 -/
structure Comparator (wireCount : Nat) where
  left : Fin wireCount
  right : Fin wireCount

namespace Comparator

variable {wireCount : Nat}

/-- 是否交换：右值严格小于左值时交换。 -/
def swaps (comparator : Comparator wireCount) (state : Fin wireCount → Nat) : Bool :=
  decide (state comparator.right < state comparator.left)

/-- 比较器对应的位置置换：交换或保持不变。 -/
def applyPerm (comparator : Comparator wireCount) (state : Fin wireCount → Nat) :
    Equiv.Perm (Fin wireCount) :=
  if comparator.swaps state then Equiv.swap comparator.left comparator.right else 1

/-- 应用比较器后的线值。 -/
def apply (comparator : Comparator wireCount) (state : Fin wireCount → Nat) :
    Fin wireCount → Nat :=
  fun wire => state (comparator.applyPerm state wire)

end Comparator

/-- 执行整个比较网络，返回最终线值、交换比特序列与总位置置换。 -/
def runComparisonNetwork {wireCount : Nat} (comparators : List (Comparator wireCount))
    (state : Fin wireCount → Nat) :
    (Fin wireCount → Nat) × List Bool × Equiv.Perm (Fin wireCount) :=
  match comparators with
  | [] => (state, [], 1)
  | comparator :: rest =>
      let switched := comparator.swaps state
      let restResult := runComparisonNetwork rest (comparator.apply state)
      (restResult.1, switched :: restResult.2.1,
        restResult.2.2.trans (comparator.applyPerm state))

/-- 交换比特序列诱导的位置置换。 -/
def inducedPerm {wireCount : Nat} :
    List (Comparator wireCount) → List Bool → Equiv.Perm (Fin wireCount)
  | [], _ => 1
  | _comparator :: rest, _switched :: outcomes =>
      (inducedPerm rest outcomes).trans
        (if _switched then Equiv.swap _comparator.left _comparator.right else 1)
  | _ :: _, [] => 1

/-- 最终线值等于按总位置置换读取初始状态。 -/
theorem runComparisonNetwork_state_eq {wireCount : Nat}
    (comparators : List (Comparator wireCount)) (state : Fin wireCount → Nat) :
    (runComparisonNetwork comparators state).1 =
      fun wire => state ((runComparisonNetwork comparators state).2.2 wire) := by
  induction comparators generalizing state with
  | nil => rfl
  | cons comparator rest inductionHypothesis =>
      simp only [runComparisonNetwork]
      rw [inductionHypothesis (comparator.apply state)]
      funext wire
      rfl

/-- 总位置置换只由交换比特序列决定。 -/
theorem runComparisonNetwork_perm_eq_induced {wireCount : Nat}
    (comparators : List (Comparator wireCount)) (state : Fin wireCount → Nat) :
    (runComparisonNetwork comparators state).2.2 =
      inducedPerm comparators (runComparisonNetwork comparators state).2.1 := by
  induction comparators generalizing state with
  | nil => rfl
  | cons comparator rest inductionHypothesis =>
      simp only [runComparisonNetwork, inducedPerm]
      rw [inductionHypothesis (comparator.apply state)]
      rfl

/-- 交换比特序列的长度等于比较器个数。 -/
theorem runComparisonNetwork_outcomes_length {wireCount : Nat}
    (comparators : List (Comparator wireCount)) (state : Fin wireCount → Nat) :
    (runComparisonNetwork comparators state).2.1.length = comparators.length := by
  induction comparators generalizing state with
  | nil => rfl
  | cons comparator rest inductionHypothesis =>
      simp [runComparisonNetwork, inductionHypothesis]

/-- 网络对所有输入排列都正确排序：最终位置置换把输入按值严格递增排列。 -/
def SortsPermutations {wireCount : Nat} (comparators : List (Comparator wireCount)) : Prop :=
  ∀ input : Equiv.Perm (Fin wireCount),
    ComparisonTree.SortedOutput (fun index => input index)
      (runComparisonNetwork comparators (fun index => input index)).2.2

/-- 输入排列产生的交换比特序列。 -/
def outcomeList {wireCount : Nat} (comparators : List (Comparator wireCount))
    (input : Equiv.Perm (Fin wireCount)) : List Bool :=
  (runComparisonNetwork comparators (fun index => input index)).2.1

theorem outcomeList_length {wireCount : Nat} (comparators : List (Comparator wireCount))
    (input : Equiv.Perm (Fin wireCount)) :
    (outcomeList comparators input).length = comparators.length :=
  runComparisonNetwork_outcomes_length comparators _

/-- 把交换比特序列打包成固定长度的函数，便于计数。 -/
def outcomeFunction {wireCount : Nat} (comparators : List (Comparator wireCount))
    (input : Equiv.Perm (Fin wireCount)) : Fin comparators.length → Bool :=
  fun index =>
    (outcomeList comparators input).get
      ⟨index.val, by simp [outcomeList_length]⟩

/-- 正确排序的网络给出的交换比特映射是单射。 -/
theorem outcomeFunction_injective {wireCount : Nat}
    (comparators : List (Comparator wireCount)) (sorts : SortsPermutations comparators) :
    Function.Injective (outcomeFunction comparators) := by
  intro input other sameFunction
  have sameOutcomes : outcomeList comparators input =
      outcomeList comparators other := by
    apply List.ext_get
    · rw [outcomeList_length, outcomeList_length]
    · intro index firstBound secondBound
      have pointwise := congrFun sameFunction
        ⟨index, by simpa [outcomeList_length] using firstBound⟩
      simpa [outcomeFunction, firstBound, secondBound] using pointwise
  let inputPerm := (runComparisonNetwork comparators (fun index => input index)).2.2
  let otherPerm := (runComparisonNetwork comparators (fun index => other index)).2.2
  have samePerm : inputPerm = otherPerm := by
    have inputInduced := runComparisonNetwork_perm_eq_induced comparators
      (fun index => input index)
    have otherInduced := runComparisonNetwork_perm_eq_induced comparators
      (fun index => other index)
    have sameOutcomes' :
        (runComparisonNetwork comparators (fun index => input index)).2.1 =
          (runComparisonNetwork comparators (fun index => other index)).2.1 := by
      simpa [outcomeList] using sameOutcomes
    simp only [inputPerm, otherPerm]
    rw [inputInduced, otherInduced, sameOutcomes']
  have inputSorted := sorts input
  have otherSorted := sorts other
  have inputSymm : inputPerm = input.symm :=
    ComparisonTree.sortedOutput_order_eq_symm input inputPerm inputSorted
  have otherSymm : otherPerm = other.symm :=
    ComparisonTree.sortedOutput_order_eq_symm other otherPerm otherSorted
  have symmEquality : input.symm = other.symm := by
    rw [← inputSymm, ← otherSymm]
    exact samePerm
  calc
    input = input.symm.symm := (Equiv.symm_symm input).symm
    _ = other.symm.symm := by rw [symmEquality]
    _ = other := Equiv.symm_symm other

/-- 比较排序网络的显式下界 `n! ≤ 2^m`。 -/
theorem sorting_network_comparator_lower_bound {wireCount : Nat}
    (comparators : List (Comparator wireCount)) (sorts : SortsPermutations comparators) :
    Nat.factorial wireCount ≤ 2 ^ comparators.length := by
  have injective := outcomeFunction_injective comparators sorts
  have cardinality := Fintype.card_le_of_injective (outcomeFunction comparators) injective
  simpa [Fintype.card_perm, Fintype.card_fin, Fintype.card_pi_const, Fintype.card_bool]
    using cardinality

/-- 比较器太少时不存在正确的比较排序网络。 -/
theorem no_sorting_network_of_too_few {wireCount : Nat}
    (comparators : List (Comparator wireCount))
    (tooFew : 2 ^ comparators.length < Nat.factorial wireCount) :
    ¬ SortsPermutations comparators := by
  intro sorts
  have bound := sorting_network_comparator_lower_bound comparators sorts
  omega

end DeltaCircuit.BooleanComplexity
