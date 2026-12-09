/-
# 愚弄集下界

本文件把通信复杂度的愚弄集（fooling set）技巧写成 DeltaCircuit 的撞车论证：

* 确定性两方协议是一棵二叉转写树；
* 每个叶子是一条完整通信记录（发送比特序列）加输出；
* 若两对输入到达同一叶子，则它们的交叉组合也到达该叶子（矩形性质）；
* 愚弄集要求任意两对的对角输出为真、至少一个交叉输出为假；
* 因此愚弄集到叶子的映射是单射，`|S| ≤ 叶子数 ≤ 2^深度`。

推论：equality 的任意确定性两方协议至少需要 `n` 比特通信，
这比单向 equality 的鸽巢论证更强。
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

namespace DeltaCircuit.CommunicationComplexity

/-- 确定性两方协议树：叶输出一个比特；内部节点由某一方根据自己的输入决定发送 0 或 1。 -/
inductive Protocol (inputCount : Nat) where
  | leaf (output : Bool)
  | alice (decision : (Fin inputCount → Bool) → Bool)
      (ifZero ifOne : Protocol inputCount)
  | bob (decision : (Fin inputCount → Bool) → Bool)
      (ifZero ifOne : Protocol inputCount)

namespace Protocol

variable {inputCount : Nat}

/-- 一条叶子：完整通信记录（发送比特序列）与输出。 -/
abbrev Leaf := List Bool × Bool

/-- 在通信记录前加一个发送比特。 -/
def consLeaf (bit : Bool) (leaf : Leaf) : Leaf := (bit :: leaf.1, leaf.2)

theorem consLeaf_injective (bit : Bool) : Function.Injective (consLeaf bit) := by
  intro left right same
  cases left with
  | mk leftPath leftOutput =>
      cases right with
      | mk rightPath rightOutput =>
          simp only [consLeaf, Prod.mk.injEq, List.cons.injEq, true_and] at same
          exact Prod.ext same.1 same.2

theorem consLeaf_disjoint (left right : Finset Leaf) :
    Disjoint (left.image (consLeaf false)) (right.image (consLeaf true)) := by
  rw [Finset.disjoint_left]
  intro leaf leftMember rightMember
  obtain ⟨leftLeaf, _, leftEquality⟩ := Finset.mem_image.mp leftMember
  obtain ⟨rightLeaf, _, rightEquality⟩ := Finset.mem_image.mp rightMember
  have same : consLeaf false leftLeaf = consLeaf true rightLeaf := by
    rw [leftEquality, rightEquality]
  simp [consLeaf] at same

/-- 协议的所有叶子。 -/
def leaves : Protocol inputCount → Finset Leaf
  | .leaf output => {([], output)}
  | .alice _ ifZero ifOne =>
      (ifZero.leaves.image (consLeaf false)) ∪ (ifOne.leaves.image (consLeaf true))
  | .bob _ ifZero ifOne =>
      (ifZero.leaves.image (consLeaf false)) ∪ (ifOne.leaves.image (consLeaf true))

/-- 沿双方输入实际到达的叶子。 -/
def runLeaf : Protocol inputCount → (Fin inputCount → Bool) → (Fin inputCount → Bool) → Leaf
  | .leaf output, _, _ => ([], output)
  | .alice decision ifZero ifOne, aliceInput, bobInput =>
      if decision aliceInput then
        consLeaf true (runLeaf ifOne aliceInput bobInput)
      else
        consLeaf false (runLeaf ifZero aliceInput bobInput)
  | .bob decision ifZero ifOne, aliceInput, bobInput =>
      if decision bobInput then
        consLeaf true (runLeaf ifOne aliceInput bobInput)
      else
        consLeaf false (runLeaf ifZero aliceInput bobInput)

/-- 协议在给定双方输入下的输出。 -/
def run (protocol : Protocol inputCount) (aliceInput bobInput : Fin inputCount → Bool) : Bool :=
  (protocol.runLeaf aliceInput bobInput).2

/-- 协议正确计算目标函数。 -/
def Correct (protocol : Protocol inputCount)
    (target : (Fin inputCount → Bool) → (Fin inputCount → Bool) → Bool) : Prop :=
  ∀ aliceInput bobInput, protocol.run aliceInput bobInput = target aliceInput bobInput

/-- 协议树深度：最长路径的通信比特数。 -/
def depth : Protocol inputCount → Nat
  | .leaf _ => 0
  | .alice _ ifZero ifOne => 1 + max ifZero.depth ifOne.depth
  | .bob _ ifZero ifOne => 1 + max ifZero.depth ifOne.depth

/-- 叶子数。 -/
def leafCount : Protocol inputCount → Nat
  | .leaf _ => 1
  | .alice _ ifZero ifOne => ifZero.leafCount + ifOne.leafCount
  | .bob _ ifZero ifOne => ifZero.leafCount + ifOne.leafCount

/-- 实际到达的叶子属于叶子集合。 -/
theorem runLeaf_mem_leaves (protocol : Protocol inputCount)
    (aliceInput bobInput : Fin inputCount → Bool) :
    protocol.runLeaf aliceInput bobInput ∈ protocol.leaves := by
  induction protocol with
  | leaf output => simp [runLeaf, leaves]
  | alice decision ifZero ifOne zeroHypothesis oneHypothesis =>
      by_cases choose : decision aliceInput
      · simp only [runLeaf]
        rw [ite_eq_left choose]
        simp only [leaves]
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨ifOne.runLeaf aliceInput bobInput, oneHypothesis, rfl⟩))
      · simp only [runLeaf]
        rw [ite_eq_right choose]
        simp only [leaves]
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
          ⟨ifZero.runLeaf aliceInput bobInput, zeroHypothesis, rfl⟩))
  | bob decision ifZero ifOne zeroHypothesis oneHypothesis =>
      by_cases choose : decision bobInput
      · simp only [runLeaf]
        rw [ite_eq_left choose]
        simp only [leaves]
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨ifOne.runLeaf aliceInput bobInput, oneHypothesis, rfl⟩))
      · simp only [runLeaf]
        rw [ite_eq_right choose]
        simp only [leaves]
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
          ⟨ifZero.runLeaf aliceInput bobInput, zeroHypothesis, rfl⟩))

/-- 叶子数不超过二的深度次方。 -/
theorem leafCount_le_pow_depth (protocol : Protocol inputCount) :
    protocol.leafCount ≤ 2 ^ protocol.depth := by
  induction protocol with
  | leaf output => simp [leafCount, depth]
  | alice decision ifZero ifOne zeroHypothesis oneHypothesis =>
      simp only [leafCount, depth]
      have exponentIdentity : 1 + max ifZero.depth ifOne.depth =
          max ifZero.depth ifOne.depth + 1 := by omega
      rw [exponentIdentity, Nat.pow_succ]
      have leftPower : 2 ^ ifZero.depth ≤ 2 ^ max ifZero.depth ifOne.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have rightPower : 2 ^ ifOne.depth ≤ 2 ^ max ifZero.depth ifOne.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      omega
  | bob decision ifZero ifOne zeroHypothesis oneHypothesis =>
      simp only [leafCount, depth]
      have exponentIdentity : 1 + max ifZero.depth ifOne.depth =
          max ifZero.depth ifOne.depth + 1 := by omega
      rw [exponentIdentity, Nat.pow_succ]
      have leftPower : 2 ^ ifZero.depth ≤ 2 ^ max ifZero.depth ifOne.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have rightPower : 2 ^ ifOne.depth ≤ 2 ^ max ifZero.depth ifOne.depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      omega

/-- 叶子集合的基数不超过叶子数。 -/
theorem leaves_card_le_leafCount (protocol : Protocol inputCount) :
    protocol.leaves.card ≤ protocol.leafCount := by
  induction protocol with
  | leaf output => simp [leaves, leafCount]
  | alice decision ifZero ifOne zeroHypothesis oneHypothesis =>
      simp only [leaves, leafCount]
      rw [Finset.card_union_of_disjoint (consLeaf_disjoint _ _)]
      have leftCard := Finset.card_image_of_injective ifZero.leaves
        (consLeaf_injective false)
      have rightCard := Finset.card_image_of_injective ifOne.leaves
        (consLeaf_injective true)
      omega
  | bob decision ifZero ifOne zeroHypothesis oneHypothesis =>
      simp only [leaves, leafCount]
      rw [Finset.card_union_of_disjoint (consLeaf_disjoint _ _)]
      have leftCard := Finset.card_image_of_injective ifZero.leaves
        (consLeaf_injective false)
      have rightCard := Finset.card_image_of_injective ifOne.leaves
        (consLeaf_injective true)
      omega

/--
矩形性质：若两对输入到达同一叶子，则两个交叉组合也到达同一叶子。
这是确定性协议的核心结构，也是撞车论证的唯一来源。
-/
theorem runLeaf_cross_eq {protocol : Protocol inputCount}
    {aliceLeft aliceRight bobLeft bobRight : Fin inputCount → Bool}
    (same : protocol.runLeaf aliceLeft bobLeft = protocol.runLeaf aliceRight bobRight) :
    protocol.runLeaf aliceLeft bobRight = protocol.runLeaf aliceLeft bobLeft ∧
      protocol.runLeaf aliceRight bobLeft = protocol.runLeaf aliceLeft bobLeft := by
  induction protocol with
  | leaf output => simp [runLeaf]
  | alice decision ifZero ifOne zeroHypothesis oneHypothesis =>
      by_cases leftChoice : decision aliceLeft <;>
        by_cases rightChoice : decision aliceRight
      · have sameCons : consLeaf true (ifOne.runLeaf aliceLeft bobLeft) =
            consLeaf true (ifOne.runLeaf aliceRight bobRight) := by
          have h := same
          simp only [runLeaf] at h
          rw [ite_eq_left leftChoice, ite_eq_left rightChoice] at h
          exact h
        obtain ⟨crossRight, crossLeft⟩ := oneHypothesis (consLeaf_injective true sameCons)
        exact ⟨by simp [runLeaf, leftChoice, rightChoice, consLeaf, crossRight],
          by simp [runLeaf, leftChoice, rightChoice, consLeaf, crossLeft]⟩
      · have h := same
        simp only [runLeaf] at h
        rw [ite_eq_left leftChoice, ite_eq_right rightChoice] at h
        simp [consLeaf] at h
      · have h := same
        simp only [runLeaf] at h
        rw [ite_eq_right leftChoice, ite_eq_left rightChoice] at h
        simp [consLeaf] at h
      · have sameCons : consLeaf false (ifZero.runLeaf aliceLeft bobLeft) =
            consLeaf false (ifZero.runLeaf aliceRight bobRight) := by
          have h := same
          simp only [runLeaf] at h
          rw [ite_eq_right leftChoice, ite_eq_right rightChoice] at h
          exact h
        obtain ⟨crossRight, crossLeft⟩ := zeroHypothesis (consLeaf_injective false sameCons)
        exact ⟨by simp [runLeaf, leftChoice, rightChoice, consLeaf, crossRight],
          by simp [runLeaf, leftChoice, rightChoice, consLeaf, crossLeft]⟩
  | bob decision ifZero ifOne zeroHypothesis oneHypothesis =>
      by_cases leftChoice : decision bobLeft <;>
        by_cases rightChoice : decision bobRight
      · have sameCons : consLeaf true (ifOne.runLeaf aliceLeft bobLeft) =
            consLeaf true (ifOne.runLeaf aliceRight bobRight) := by
          have h := same
          simp only [runLeaf] at h
          rw [ite_eq_left leftChoice, ite_eq_left rightChoice] at h
          exact h
        obtain ⟨crossRight, crossLeft⟩ := oneHypothesis (consLeaf_injective true sameCons)
        exact ⟨by simp [runLeaf, leftChoice, rightChoice, consLeaf, crossRight],
          by simp [runLeaf, leftChoice, rightChoice, consLeaf, crossLeft]⟩
      · have h := same
        simp only [runLeaf] at h
        rw [ite_eq_left leftChoice, ite_eq_right rightChoice] at h
        simp [consLeaf] at h
      · have h := same
        simp only [runLeaf] at h
        rw [ite_eq_right leftChoice, ite_eq_left rightChoice] at h
        simp [consLeaf] at h
      · have sameCons : consLeaf false (ifZero.runLeaf aliceLeft bobLeft) =
            consLeaf false (ifZero.runLeaf aliceRight bobRight) := by
          have h := same
          simp only [runLeaf] at h
          rw [ite_eq_right leftChoice, ite_eq_right rightChoice] at h
          exact h
        obtain ⟨crossRight, crossLeft⟩ := zeroHypothesis (consLeaf_injective false sameCons)
        exact ⟨by simp [runLeaf, leftChoice, rightChoice, consLeaf, crossRight],
          by simp [runLeaf, leftChoice, rightChoice, consLeaf, crossLeft]⟩

end Protocol

open Protocol

/-- 愚弄集：对角输出全为真，任意两对至少有一个交叉输出为假。 -/
def FoolingSet {inputCount : Nat}
    (target : (Fin inputCount → Bool) → (Fin inputCount → Bool) → Bool)
    (pairs : Finset ((Fin inputCount → Bool) × (Fin inputCount → Bool))) : Prop :=
  (∀ pair ∈ pairs, target pair.1 pair.2 = true) ∧
    ∀ pair ∈ pairs, ∀ other ∈ pairs, pair ≠ other →
      target pair.1 other.2 = false ∨ target other.1 pair.2 = false

/-- 愚弄集大小不超过协议叶子数的二的深度次方。 -/
theorem foolingSet_card_le_pow_depth {inputCount : Nat} (protocol : Protocol inputCount)
    (target : (Fin inputCount → Bool) → (Fin inputCount → Bool) → Bool)
    (correct : protocol.Correct target)
    (pairs : Finset ((Fin inputCount → Bool) × (Fin inputCount → Bool)))
    (fooling : FoolingSet target pairs) :
    pairs.card ≤ 2 ^ protocol.depth := by
  let leafOf : (Fin inputCount → Bool) × (Fin inputCount → Bool) → Protocol.Leaf :=
    fun pair => protocol.runLeaf pair.1 pair.2
  have injectiveOn : Set.InjOn leafOf ↑pairs := by
    intro left leftMember right rightMember same
    by_contra different
    have leftTrue : target left.1 left.2 = true := fooling.1 left leftMember
    have rightTrue : target right.1 right.2 = true := fooling.1 right rightMember
    have cross := protocol.runLeaf_cross_eq same
    have crossOne : target left.1 right.2 = true := by
      have runEquality : protocol.run left.1 right.2 = protocol.run left.1 left.2 := by
        show (protocol.runLeaf left.1 right.2).2 = (protocol.runLeaf left.1 left.2).2
        exact congrArg Prod.snd cross.1
      rw [← correct left.1 right.2, runEquality, correct left.1 left.2, leftTrue]
    have crossTwo : target right.1 left.2 = true := by
      have runEquality : protocol.run right.1 left.2 = protocol.run left.1 left.2 := by
        show (protocol.runLeaf right.1 left.2).2 = (protocol.runLeaf left.1 left.2).2
        exact congrArg Prod.snd cross.2
      rw [← correct right.1 left.2, runEquality, correct left.1 left.2, leftTrue]
    rcases fooling.2 left leftMember right rightMember different with hfalse | hfalse
    · rw [crossOne] at hfalse
      simp at hfalse
    · rw [crossTwo] at hfalse
      simp at hfalse
  have imageCard : (pairs.image leafOf).card = pairs.card :=
    Finset.card_image_of_injOn injectiveOn
  have imageSubset : pairs.image leafOf ⊆ protocol.leaves := by
    intro leaf member
    obtain ⟨pair, _, pairEquality⟩ := Finset.mem_image.mp member
    rw [← pairEquality]
    exact protocol.runLeaf_mem_leaves pair.1 pair.2
  have imageBound : pairs.card ≤ protocol.leaves.card := by
    rw [← imageCard]
    exact Finset.card_le_card imageSubset
  exact imageBound.trans
    (le_trans protocol.leaves_card_le_leafCount protocol.leafCount_le_pow_depth)

/-- equality 目标函数：双方输入相等时输出真。 -/
def equalityTarget {inputCount : Nat}
    (aliceInput bobInput : Fin inputCount → Bool) : Bool :=
  decide (aliceInput = bobInput)

/-- equality 的对角愚弄集。 -/
def diagonalPairs (inputCount : Nat) :
    Finset ((Fin inputCount → Bool) × (Fin inputCount → Bool)) :=
  Finset.univ.image fun values => (values, values)

theorem diagonalPairs_card (inputCount : Nat) :
    (diagonalPairs inputCount).card = 2 ^ inputCount := by
  unfold diagonalPairs
  rw [Finset.card_image_of_injective _ (by
    intro left right same
    exact congrArg Prod.fst same)]
  simp [Fintype.card_bool]

/-- 对角集合是 equality 的愚弄集。 -/
theorem equality_foolingSet (inputCount : Nat) :
    FoolingSet (equalityTarget (inputCount := inputCount)) (diagonalPairs inputCount) := by
  refine ⟨?_, ?_⟩
  · intro pair member
    obtain ⟨values, _, pairEquality⟩ := Finset.mem_image.mp member
    rw [← pairEquality]
    simp [equalityTarget]
  · intro pair member other otherMember different
    obtain ⟨values, _, pairEquality⟩ := Finset.mem_image.mp member
    obtain ⟨otherValues, _, otherEquality⟩ := Finset.mem_image.mp otherMember
    rw [← pairEquality, ← otherEquality]
    have valuesDifferent : values ≠ otherValues := by
      intro same
      exact different (by rw [← pairEquality, ← otherEquality, same])
    exact Or.inl (by simp [equalityTarget, valuesDifferent])

/-- equality 的确定性两方协议至少需要 `n` 比特通信。 -/
theorem equality_depth_lower_bound {inputCount : Nat} (protocol : Protocol inputCount)
    (correct : protocol.Correct (equalityTarget (inputCount := inputCount))) :
    inputCount ≤ protocol.depth := by
  have fooling := equality_foolingSet inputCount
  have bound := foolingSet_card_le_pow_depth protocol
    (equalityTarget (inputCount := inputCount)) correct (diagonalPairs inputCount) fooling
  rw [diagonalPairs_card] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

end DeltaCircuit.CommunicationComplexity
