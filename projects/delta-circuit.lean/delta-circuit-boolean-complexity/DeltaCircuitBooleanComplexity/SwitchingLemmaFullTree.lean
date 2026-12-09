/-
# Switching Lemma：全查询规范判定树

编码计数需要一条“每个项的全部文字都被依次查询”的路径：
项的满足分支继续查询本项剩余文字，否证分支进入死链（查询剩余文字后到假叶），
假叶接上后续项的子树，并按路径限制后续 DNF。

这样任何一条根到叶的路径都把所经过的每个项的全部文字查询一遍，
这正是 Beame 编码中“块”（chunk）结构的基础。

本文件给出：

* `deadChain` / `liveChain`：单个项的查询链；
* `graft`：把链上的假叶接到后续 DNF 的树上，并按路径限制后续 DNF；
* `fullTreeAux` / `fullTree`：全查询规范判定树；
* 语义正确性：全查询树与原 DNF 求值一致。
-/
import DeltaCircuitBooleanComplexity.SwitchingLemmaLiveTerms

namespace DeltaCircuit.BooleanComplexity

namespace DecisionTree

variable {inputCount : Nat}

/-- 死链：按序查询剩余文字，所有叶子为假。 -/
def deadChain : Term inputCount → DecisionTree inputCount
  | [] => .leaf false
  | literal :: rest => .node literal.index (deadChain rest) (deadChain rest)

/-- 活链：按序查询项的全部文字；满足分支继续查询，否证分支进入死链。 -/
def liveChain : Term inputCount → DecisionTree inputCount
  | [] => .leaf true
  | literal :: rest =>
      if literal.value then
        .node literal.index (deadChain rest) (liveChain rest)
      else
        .node literal.index (liveChain rest) (deadChain rest)

/-- 死链求值恒为假。 -/
theorem deadChain_evaluate (term : Term inputCount) (values : Fin inputCount → Bool) :
    (deadChain term).evaluate values = false := by
  induction term with
  | nil => rfl
  | cons literal rest inductionHypothesis =>
      simp only [deadChain, DecisionTree.evaluate_node]
      by_cases branching : values literal.index <;> simp [branching, inductionHypothesis]

/-- 活链与项的合取求值一致。 -/
theorem liveChain_evaluate (term : Term inputCount) (values : Fin inputCount → Bool) :
    (liveChain term).evaluate values = term.evaluate values := by
  induction term with
  | nil => rfl
  | cons literal rest inductionHypothesis =>
      rw [liveChain]
      by_cases literalValue : literal.value
      · rw [if_pos literalValue]
        simp only [DecisionTree.evaluate_node]
        by_cases branching : values literal.index
        · rw [if_pos branching]
          rw [inductionHypothesis]
          simp [Term.evaluate_cons, Literal.evaluate, literalValue, branching]
        · rw [if_neg branching]
          rw [deadChain_evaluate]
          simp [Term.evaluate_cons, Literal.evaluate, literalValue, branching]
      · rw [if_neg literalValue]
        simp only [DecisionTree.evaluate_node]
        by_cases branching : values literal.index
        · rw [if_pos branching]
          rw [deadChain_evaluate]
          simp [Term.evaluate_cons, Literal.evaluate, literalValue, branching]
        · rw [if_neg branching]
          rw [inductionHypothesis]
          simp [Term.evaluate_cons, Literal.evaluate, literalValue, branching]

/-- 部分赋值延拓在相容全赋值上不变。 -/
theorem Restriction.extend_eq_of_consistent (path : Fin inputCount → Option Bool)
    (values : Fin inputCount → Bool)
    (consistent : ∀ index value, path index = some value → values index = value) :
    Restriction.extend path values = values := by
  funext index
  unfold Restriction.extend
  cases marked : path index with
  | none => rfl
  | some value => rw [consistent index value marked]

mutual
/-- 把链上的假叶接到后续 DNF 的树上，并按路径限制后续 DNF。 -/
def graft (fuel : Nat) (path : Fin inputCount → Option Bool) :
    DecisionTree inputCount → Dnf inputCount → DecisionTree inputCount
  | .leaf true, _ => .leaf true
  | .leaf false, rest => fullTreeAux fuel (Dnf.restrictAt path rest)
  | .node index zero one, rest =>
      .node index (graft fuel (Function.update path index (some false)) zero rest)
                  (graft fuel (Function.update path index (some true)) one rest)

/-- 全查询规范判定树（燃料式）。 -/
def fullTreeAux : Nat → Dnf inputCount → DecisionTree inputCount
  | 0, _ => .leaf false
  | fuel + 1, dnf =>
      match dnf with
      | [] => .leaf false
      | [] :: _ => .leaf true
      | (literal :: lits) :: rest =>
          graft fuel (fun _ => none) (liveChain (literal :: lits)) rest
end

/-- 全查询规范判定树。 -/
def fullTree (dnf : Dnf inputCount) : DecisionTree inputCount :=
  fullTreeAux (dnf.length + 1) dnf

/-- 接树在相容赋值下保持语义：链的真值或后续 DNF 的真值。 -/
theorem graft_evaluate (fuel : Nat)
    (inductionHypothesis : ∀ (dnf : Dnf inputCount), dnf.length + 1 ≤ fuel →
      ∀ values : Fin inputCount → Bool,
        (fullTreeAux fuel dnf).evaluate values = dnf.evaluate values) :
    ∀ (tree : DecisionTree inputCount) (rest : Dnf inputCount)
      (path : Fin inputCount → Option Bool) (values : Fin inputCount → Bool),
      rest.length + 1 ≤ fuel →
      (∀ index value, path index = some value → values index = value) →
      (graft fuel path tree rest).evaluate values =
        (tree.evaluate values || rest.evaluate values) := by
  intro tree
  induction tree with
  | leaf value =>
      intro rest path values enough consistent
      cases value with
      | true => simp [graft]
      | false =>
          simp only [graft]
          rw [inductionHypothesis (Dnf.restrictAt path rest)]
          · rw [Dnf.evaluate_restrictAt,
              Restriction.extend_eq_of_consistent path values consistent]
            rfl
          · have lengthBound := Dnf.length_restrictAt_le path rest
            omega
  | node index zero one zeroHypothesis oneHypothesis =>
      intro rest path values enough consistent
      simp only [graft, DecisionTree.evaluate_node]
      by_cases branching : values index
      · rw [if_pos branching]
        have consistentTrue :
            ∀ other value, Function.update path index (some true) other = some value →
              values other = value := by
          intro other value marked
          by_cases same : other = index
          · subst same
            rw [Function.update_self] at marked
            have valueEquality : value = true := (Option.some.inj marked).symm
            subst valueEquality
            exact branching
          · rw [Function.update_of_ne same] at marked
            exact consistent other value marked
        rw [oneHypothesis rest (Function.update path index (some true)) values enough consistentTrue]
        simp [branching]
      · rw [if_neg branching]
        have consistentFalse :
            ∀ other value, Function.update path index (some false) other = some value →
              values other = value := by
          intro other value marked
          by_cases same : other = index
          · subst same
            rw [Function.update_self] at marked
            have valueEquality : value = false := (Option.some.inj marked).symm
            subst valueEquality
            cases equality : values other <;> simp_all
          · rw [Function.update_of_ne same] at marked
            exact consistent other value marked
        rw [zeroHypothesis rest (Function.update path index (some false)) values enough consistentFalse]
        simp [branching]

/-- 全查询树与原 DNF 在燃料充足时求值一致。 -/
theorem fullTreeAux_evaluate (fuel : Nat) :
    ∀ (dnf : Dnf inputCount), dnf.length + 1 ≤ fuel →
      ∀ values : Fin inputCount → Bool,
        (fullTreeAux fuel dnf).evaluate values = dnf.evaluate values := by
  induction fuel with
  | zero =>
      intro dnf enough values
      simp at enough
  | succ fuel inductionHypothesis =>
      intro dnf enough values
      cases dnf with
      | nil => simp [fullTreeAux]
      | cons term rest =>
          cases term with
          | nil => simp [fullTreeAux]
          | cons literal lits =>
              simp only [fullTreeAux]
              rw [graft_evaluate fuel inductionHypothesis (liveChain (literal :: lits)) rest
                (fun _ => none) values]
              · rw [liveChain_evaluate]
                rfl
              · simp only [List.length_cons] at enough
                omega
              · intro index value marked
                simp at marked

/-- 全查询树求值正确。 -/
theorem fullTree_evaluate (dnf : Dnf inputCount)
    (values : Fin inputCount → Bool) :
    (fullTree dnf).evaluate values = dnf.evaluate values :=
  fullTreeAux_evaluate (dnf.length + 1) dnf (by omega) values

end DecisionTree

namespace Dnf

variable {inputCount : Nat}

/-- 坏限制：限制后的全查询树高度至少为 `depth`。 -/
def IsBad (restriction : RandomRestriction inputCount) (dnf : Dnf inputCount)
    (depth : Nat) : Prop :=
  depth ≤ (DecisionTree.fullTree (restrict restriction dnf)).height

end Dnf

namespace DecisionTree

variable {inputCount : Nat}

/-- 坏限制给出长度恰为 `depth` 的全查询树路径。 -/
theorem exists_findPath_of_isBad (restriction : RandomRestriction inputCount)
    (dnf : Dnf inputCount) (depth : Nat) (bad : dnf.IsBad restriction depth) :
    ∃ path : List (Fin inputCount × Bool),
      findPath depth (fullTree (Dnf.restrict restriction dnf)) = some path := by
  unfold Dnf.IsBad at bad
  have somePath := findPath_isSome_of_height_ge depth
    (fullTree (Dnf.restrict restriction dnf)) bad
  exact Option.isSome_iff_exists.mp somePath

end DecisionTree

end DeltaCircuit.BooleanComplexity
