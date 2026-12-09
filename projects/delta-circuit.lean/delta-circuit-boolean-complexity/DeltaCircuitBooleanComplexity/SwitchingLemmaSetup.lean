/-
# Switching Lemma 的准备：随机限制与坏路径

本文件给出计数式 Switching Lemma 所需的对象：

* `RandomRestriction`：自由变量集合 + 所有变量的固定值（自由变量上的固定值被忽略）；
* 限制后的 DNF 求值（与全赋值延拓一致）；
* “坏限制”：限制后的规范判定树高度至少为 `d`；
* 判定树的左优先长路径提取 `DecisionTree.findPath`，
  以及高度足够时路径存在的引理。

后续计数论证把每个坏限制送到“把路径变量固定为满足值后的限制 + 位置/取值建议”，
这些定义是编码器的入口。
-/
import DeltaCircuitBooleanComplexity.DecisionTreeNormalForm

namespace DeltaCircuit.BooleanComplexity

/-- 随机限制：`free` 中的变量自由，其余变量取固定值。
自由变量上的 `fixedValue` 不参与语义，保留它是为了无证明负担地更新。 -/
structure RandomRestriction (inputCount : Nat) where
  free : Finset (Fin inputCount)
  fixedValue : Fin inputCount → Bool
  deriving Fintype

namespace RandomRestriction

variable {inputCount : Nat}

/-- 自由变量个数。 -/
def freeCount (restriction : RandomRestriction inputCount) : Nat :=
  restriction.free.card

/-- 把限制写成部分赋值函数。 -/
def asFunction (restriction : RandomRestriction inputCount) :
    Fin inputCount → Option Bool :=
  fun index =>
    if index ∈ restriction.free then none
    else some (restriction.fixedValue index)

/-- 把自由变量交给外部赋值后的完整赋值。 -/
def extend (restriction : RandomRestriction inputCount)
    (values : Fin inputCount → Bool) : Fin inputCount → Bool :=
  fun index =>
    if index ∈ restriction.free then values index
    else restriction.fixedValue index

/-- 部分赋值语义与 `extend` 一致。 -/
theorem extend_asFunction (restriction : RandomRestriction inputCount)
    (values : Fin inputCount → Bool) :
    Restriction.extend (asFunction restriction) values = extend restriction values := by
  funext index
  by_cases member : index ∈ restriction.free <;>
    simp [Restriction.extend, asFunction, extend, member]

end RandomRestriction

namespace Dnf

variable {inputCount : Nat}

/-- 用随机限制化简 DNF。 -/
def restrict (restriction : RandomRestriction inputCount)
    (dnf : Dnf inputCount) : Dnf inputCount :=
  Dnf.restrictAt restriction.asFunction dnf

/-- 限制后的 DNF 与随机限制延拓求值一致。 -/
theorem restrict_evaluate (restriction : RandomRestriction inputCount)
    (dnf : Dnf inputCount) (values : Fin inputCount → Bool) :
    (restrict restriction dnf).evaluate values = dnf.evaluate (restriction.extend values) := by
  rw [restrict, evaluate_restrictAt, RandomRestriction.extend_asFunction]

/-- 坏限制：限制后的规范判定树高度至少为 `depth`。 -/
def IsBad (restriction : RandomRestriction inputCount) (dnf : Dnf inputCount)
    (depth : Nat) : Prop :=
  depth ≤ (canonicalTree (restrict restriction dnf)).height

end Dnf

namespace DecisionTree

variable {inputCount : Nat}

/-- 左优先地提取长度恰为 `fuel` 的路径（假定树足够深）。 -/
def findPath : Nat → DecisionTree inputCount → Option (List (Fin inputCount × Bool))
  | 0, _ => some []
  | fuel + 1, .leaf _ => none
  | fuel + 1, .node index zeroBranch oneBranch =>
      match findPath fuel zeroBranch with
      | some path => some ((index, false) :: path)
      | none =>
          match findPath fuel oneBranch with
          | some path => some ((index, true) :: path)
          | none => none

/-- 提取出的路径长度恰为燃料。 -/
theorem findPath_length (fuel : Nat) :
    ∀ (tree : DecisionTree inputCount) {path : List (Fin inputCount × Bool)},
      findPath fuel tree = some path → path.length = fuel := by
  induction fuel with
  | zero =>
      intro tree path found
      simp only [findPath, Option.some.injEq] at found
      subst found
      rfl
  | succ fuel inductionHypothesis =>
      intro tree path found
      cases tree with
      | leaf value => simp [findPath] at found
      | node index zeroBranch oneBranch =>
          unfold findPath at found
          cases zeroFound : findPath fuel zeroBranch with
          | some zeroPath =>
              rw [zeroFound] at found
              simp only [Option.some.injEq] at found
              subst found
              simp only [List.length_cons]
              have := inductionHypothesis zeroBranch zeroFound
              omega
          | none =>
              rw [zeroFound] at found
              cases oneFound : findPath fuel oneBranch with
              | some onePath =>
                  rw [oneFound] at found
                  simp only [Option.some.injEq] at found
                  subst found
                  simp only [List.length_cons]
                  have := inductionHypothesis oneBranch oneFound
                  omega
              | none => simp [oneFound] at found

/-- 树高至少为燃料时，长路径存在。 -/
theorem findPath_isSome_of_height_ge (fuel : Nat) :
    ∀ (tree : DecisionTree inputCount),
      fuel ≤ tree.height → (findPath fuel tree).isSome := by
  induction fuel with
  | zero => intro tree enough; simp [findPath]
  | succ fuel inductionHypothesis =>
      intro tree enough
      cases tree with
      | leaf value => simp [DecisionTree.height] at enough
      | node index zeroBranch oneBranch =>
          unfold findPath
          rw [DecisionTree.height_node] at enough
          cases zeroFound : findPath fuel zeroBranch with
          | some zeroPath => simp
          | none =>
              have zeroShallow : ¬ fuel ≤ zeroBranch.height := by
                intro deep
                have someZero := inductionHypothesis zeroBranch deep
                rw [zeroFound] at someZero
                simp at someZero
              have oneDeep : fuel ≤ oneBranch.height := by omega
              cases oneFound : findPath fuel oneBranch with
              | some onePath => simp
              | none =>
                  have someOne := inductionHypothesis oneBranch oneDeep
                  rw [oneFound] at someOne
                  simp at someOne

/-- 坏限制给出长度恰为 `depth` 的规范树路径。 -/
theorem exists_findPath_of_isBad (restriction : RandomRestriction inputCount)
    (dnf : Dnf inputCount) (depth : Nat) (bad : dnf.IsBad restriction depth) :
    ∃ path : List (Fin inputCount × Bool),
      findPath depth (Dnf.canonicalTree (Dnf.restrict restriction dnf)) = some path := by
  unfold Dnf.IsBad at bad
  have somePath := findPath_isSome_of_height_ge depth
    (Dnf.canonicalTree (Dnf.restrict restriction dnf)) bad
  exact Option.isSome_iff_exists.mp somePath

end DecisionTree

end DeltaCircuit.BooleanComplexity
