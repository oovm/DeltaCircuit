/-
# 比较排序的叶子下界

本文件把比较排序表示为二叉比较树。每个内部节点比较两个输入位置，
两个分支分别表示 `<` 与 `≥`；叶子输出一个输入位置排列。

对 `Fin n` 的 n 个互异排列，正确排序后得到不同的输出排列，
所以这些输入必须到达不同叶子。深度为 `d` 的二叉树至多有 `2^d` 个叶子，
于是得到显式下界 `n! ≤ 2^d`，即 `d ≥ log₂(n!)`。
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Order.Preorder.Finite

namespace DeltaCircuit.BooleanComplexity

/-- 只比较输入位置的二叉树，叶子记录输出的位置排列。 -/
inductive ComparisonTree (inputCount : Nat) where
  | leaf (order : Equiv.Perm (Fin inputCount))
  | compare (left right : Fin inputCount)
      (ifLess ifGreaterEqual : ComparisonTree inputCount)

namespace ComparisonTree

variable {inputCount : Nat}

/-- 沿输入实际走向的叶子。 -/
def run : ComparisonTree inputCount → (Fin inputCount → Nat) →
    Equiv.Perm (Fin inputCount)
  | .leaf order, _ => order
  | .compare left right ifLess ifGreaterEqual, values =>
      if values left < values right then
        ifLess.run values
      else
        ifGreaterEqual.run values

/-- 树深度。 -/
def depth : ComparisonTree inputCount → Nat
  | .leaf _ => 0
  | .compare _ _ ifLess ifGreaterEqual =>
      1 + max ifLess.depth ifGreaterEqual.depth

/-- 叶子数。 -/
def leafCount : ComparisonTree inputCount → Nat
  | .leaf _ => 1
  | .compare _ _ ifLess ifGreaterEqual => leafCount ifLess + leafCount ifGreaterEqual

/-- 叶子数的宽松上界 `2^depth`。 -/
theorem leafCount_le_pow_depth (tree : ComparisonTree inputCount) :
    tree.leafCount ≤ 2 ^ tree.depth := by
  induction tree with
  | leaf order => simp [leafCount, depth]
  | compare left right ifLess ifGreaterEqual leftHypothesis rightHypothesis =>
      simp only [leafCount, depth]
      have exponentIdentity : 1 + max ifLess.depth ifGreaterEqual.depth =
          max ifLess.depth ifGreaterEqual.depth + 1 := by omega
      rw [exponentIdentity, Nat.pow_succ]
      have leftPower : 2 ^ ifLess.depth ≤
          2 ^ max ifLess.depth ifGreaterEqual.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have rightPower : 2 ^ ifGreaterEqual.depth ≤
          2 ^ max ifLess.depth ifGreaterEqual.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      omega

/-- 输入是一个排列时，排序结果必须按值严格递增。 -/
def SortedOutput (values : Fin inputCount → Nat)
    (order : Equiv.Perm (Fin inputCount)) : Prop :=
  ∀ position next : Fin inputCount, position < next →
    values (order position) < values (order next)

/-- 若树对所有排列输入正确，则每个输入都得到排序结果。 -/
def SortsPermutations (tree : ComparisonTree inputCount) : Prop :=
  ∀ permutation : Equiv.Perm (Fin inputCount),
    SortedOutput (fun index => permutation index)
      (tree.run (fun index => permutation index))

/-- 收集树中全部叶子输出。 -/
def leafOrders : ComparisonTree inputCount → Finset (Equiv.Perm (Fin inputCount))
  | .leaf order => {order}
  | .compare _ _ ifLess ifGreaterEqual => ifLess.leafOrders ∪ ifGreaterEqual.leafOrders

/-- 实际到达的叶子一定包含在叶子输出集合中。 -/
theorem run_mem_leafOrders (tree : ComparisonTree inputCount)
    (values : Fin inputCount → Nat) : tree.run values ∈ tree.leafOrders := by
  induction tree with
  | leaf order => simp [run, leafOrders]
  | compare left right ifLess ifGreaterEqual leftHypothesis rightHypothesis =>
      by_cases less : values left < values right
      · simp [run, leafOrders, less, leftHypothesis]
      · simp [run, leafOrders, less, rightHypothesis]

/-- 若 `σ` 是排列输入 `p` 的递增输出顺序，则 `σ = p.symm`。 -/
theorem sortedOutput_order_eq_symm {inputCount : Nat}
    (permutation : Equiv.Perm (Fin inputCount))
    (order : Equiv.Perm (Fin inputCount))
    (sorted : SortedOutput (fun index => permutation index) order) :
    order = permutation.symm := by
  have strictMonoComposition : StrictMono fun position => permutation (order position) :=
    fun _ _ less => sorted _ _ less
  have compositionIdentity : (permutation ∘ order) = id :=
    StrictMono.eq_id strictMonoComposition
  apply Equiv.ext
  intro position
  have valueAtPosition : permutation (order position) = position :=
    congrFun compositionIdentity position
  calc
    order position = permutation.symm (permutation (order position)) :=
      (permutation.symm_apply_apply (order position)).symm
    _ = permutation.symm position := by rw [valueAtPosition]

/-- 每个输入排列都由其排序输出唯一确定。 -/
theorem run_injective_of_sorts (tree : ComparisonTree inputCount)
    (sorts : tree.SortsPermutations) :
    Function.Injective fun permutation : Equiv.Perm (Fin inputCount) =>
      tree.run (fun index => permutation index) := by
  intro left right sameRun
  have leftSorted := sortedOutput_order_eq_symm left
    (tree.run (fun index => left index)) (sorts left)
  have rightSorted := sortedOutput_order_eq_symm right
    (tree.run (fun index => right index)) (sorts right)
  have sameRun' : tree.run (fun index => left index) =
      tree.run (fun index => right index) := sameRun
  rw [sameRun'] at leftSorted
  have symmEquality : left.symm = right.symm := by
    calc
      left.symm = tree.run (fun index => right index) := leftSorted.symm
      _ = right.symm := rightSorted
  have doubleSymm := congrArg Equiv.symm symmEquality
  simpa using doubleSymm

/-- 叶子输出集合的基数不超过叶子数。 -/
theorem leafOrders_card_le_leafCount (tree : ComparisonTree inputCount) :
    tree.leafOrders.card ≤ tree.leafCount := by
  induction tree with
  | leaf order => simp [leafOrders, leafCount]
  | compare left right ifLess ifGreaterEqual leftHypothesis rightHypothesis =>
      simp only [leafOrders, leafCount]
      exact le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add leftHypothesis rightHypothesis)

/-- 叶子输出集合的基数不小于输入排列数。 -/
theorem factorial_card_le_leafOrders (tree : ComparisonTree inputCount)
    (sorts : tree.SortsPermutations) :
    Nat.factorial inputCount ≤ tree.leafOrders.card := by
  have injectiveRun := tree.run_injective_of_sorts sorts
  have imageSubset : Finset.image
      (fun permutation : Equiv.Perm (Fin inputCount) =>
        tree.run (fun index => permutation index)) Finset.univ ⊆ tree.leafOrders := by
    intro order member
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at member
    obtain ⟨permutation, rfl⟩ := member
    exact tree.run_mem_leafOrders (fun index => permutation index)
  have imageCard : (Finset.image
      (fun permutation : Equiv.Perm (Fin inputCount) =>
        tree.run (fun index => permutation index)) Finset.univ).card =
      Nat.factorial inputCount := by
    rw [Finset.card_image_of_injective _ injectiveRun]
    simp [Fintype.card_perm, Fintype.card_fin]
  rw [← imageCard]
  exact Finset.card_le_card imageSubset

/-- 比较排序树的显式深度下界 `n! ≤ 2^d`。 -/
theorem sorting_factorial_le_pow_depth (tree : ComparisonTree inputCount)
    (sorts : tree.SortsPermutations) :
    Nat.factorial inputCount ≤ 2 ^ tree.depth := by
  exact le_trans (tree.factorial_card_le_leafOrders sorts)
    (le_trans tree.leafOrders_card_le_leafCount tree.leafCount_le_pow_depth)

end ComparisonTree

end DeltaCircuit.BooleanComplexity
