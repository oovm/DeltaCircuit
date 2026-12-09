/-
# 判定树到 DNF / CNF 的范形转换

深度为 `t` 的判定树等价于一个宽度不超过 `t` 的 DNF（接受路径）
以及一个宽度不超过 `t` 的 CNF（拒绝路径）。

这是 Switching Lemma 应用中的最后一环：随机限制后若规范判定树高度
小于自由变量数，则限制后的 DNF 可改写为窄 DNF / CNF，从而与 PARITY
的宽度下界冲突。
-/
import DeltaCircuitBooleanComplexity.CnfDnfDecisionTree
import DeltaCircuitBooleanComplexity.CnfParityLowerBound

namespace DeltaCircuit.BooleanComplexity

namespace Bool

/-- 布尔合取对析取的分配律（`&&` 在 `||` 上）。 -/
theorem and_or (first second third : Bool) :
    ((first && second) || (first && third)) = (first && (second || third)) := by
  cases first <;> cases second <;> cases third <;> rfl

/-- 布尔析取对合取的分配律（`||` 在 `&&` 上）。 -/
theorem or_and (first second third : Bool) :
    ((first || second) && (first || third)) = (first || (second && third)) := by
  cases first <;> cases second <;> cases third <;> rfl

end Bool

namespace Dnf

variable {inputCount : Nat}

/-- 两个 DNF 的连接（析取）。 -/
theorem evaluate_append (first second : Dnf inputCount)
    (values : Fin inputCount → Bool) :
    (first ++ second).evaluate values =
      (first.evaluate values || second.evaluate values) := by
  induction first with
  | nil => simp
  | cons term rest inductionHypothesis =>
      simp [List.cons_append, evaluate_cons, inductionHypothesis, Bool.or_assoc]

/-- 给所有项前置同一文字后的求值。 -/
theorem evaluate_map_cons (dnf : Dnf inputCount) (literal : Literal inputCount)
    (values : Fin inputCount → Bool) :
    Dnf.evaluate (dnf.map fun term => literal :: term) values =
      (literal.evaluate values && dnf.evaluate values) := by
  induction dnf with
  | nil => simp
  | cons term rest inductionHypothesis =>
      rw [List.map_cons, evaluate_cons, Term.evaluate_cons, inductionHypothesis,
        Bool.and_or, evaluate_cons]

end Dnf

/- CNF 的每个子句是文字的析取；这里补充其布尔求值（类型复用 `Cnf`）。 -/

namespace Clause

variable {inputCount : Nat}

/-- 子句求值：至少一个文字成立。 -/
def evaluate (clause : Term inputCount) (values : Fin inputCount → Bool) : Bool :=
  clause.any fun literal => literal.evaluate values

@[simp] theorem evaluate_nil (values : Fin inputCount → Bool) :
    evaluate (inputCount := inputCount) [] values = false := rfl

@[simp] theorem evaluate_cons (literal : Literal inputCount) (rest : Term inputCount)
    (values : Fin inputCount → Bool) :
    evaluate (literal :: rest) values =
      (literal.evaluate values || evaluate rest values) := rfl

end Clause

namespace Cnf

variable {inputCount : Nat}

/-- CNF 求值：所有子句成立。 -/
def evaluate (cnf : Cnf inputCount) (values : Fin inputCount → Bool) : Bool :=
  cnf.all fun clause => Clause.evaluate clause values

@[simp] theorem evaluate_nil (values : Fin inputCount → Bool) :
    evaluate (inputCount := inputCount) [] values = true := rfl

@[simp] theorem evaluate_cons (clause : Term inputCount) (rest : Cnf inputCount)
    (values : Fin inputCount → Bool) :
    evaluate (clause :: rest) values =
      (Clause.evaluate clause values && evaluate rest values) := rfl

/-- 两个 CNF 的连接（合取）。 -/
theorem evaluate_append (first second : Cnf inputCount)
    (values : Fin inputCount → Bool) :
    evaluate (first ++ second) values =
      (evaluate first values && evaluate second values) := by
  induction first with
  | nil => simp
  | cons clause rest inductionHypothesis =>
      simp [List.cons_append, inductionHypothesis, Bool.and_assoc]

/-- 给所有子句前置同一文字后的求值。 -/
theorem evaluate_map_cons (cnf : Cnf inputCount) (literal : Literal inputCount)
    (values : Fin inputCount → Bool) :
    evaluate (cnf.map fun clause => literal :: clause) values =
      (literal.evaluate values || evaluate cnf values) := by
  induction cnf with
  | nil => simp
  | cons clause rest inductionHypothesis =>
      rw [List.map_cons, evaluate_cons, Clause.evaluate_cons, inductionHypothesis,
        Bool.or_and, evaluate_cons]

end Cnf

namespace DecisionTree

variable {inputCount : Nat}

/-- 判定树对应的 DNF：接受路径逐条取合取。 -/
def toDnf : DecisionTree inputCount → Dnf inputCount
  | .leaf true => [[]]
  | .leaf false => []
  | .node index zeroBranch oneBranch =>
      (zeroBranch.toDnf.map fun term => ⟨index, false⟩ :: term) ++
      (oneBranch.toDnf.map fun term => ⟨index, true⟩ :: term)

/-- 判定树对应的 CNF：拒绝路径逐条取析取（文字取反）。 -/
def toCnf : DecisionTree inputCount → Cnf inputCount
  | .leaf true => []
  | .leaf false => [[]]
  | .node index zeroBranch oneBranch =>
      (zeroBranch.toCnf.map fun clause => ⟨index, true⟩ :: clause) ++
      (oneBranch.toCnf.map fun clause => ⟨index, false⟩ :: clause)

@[simp] theorem toDnf_leaf_true :
    (DecisionTree.leaf (inputCount := inputCount) true).toDnf = ([[]] : Dnf inputCount) := rfl
@[simp] theorem toDnf_leaf_false :
    (DecisionTree.leaf (inputCount := inputCount) false).toDnf = ([] : Dnf inputCount) := rfl
@[simp] theorem toCnf_leaf_true :
    (DecisionTree.leaf (inputCount := inputCount) true).toCnf = ([] : Cnf inputCount) := rfl
@[simp] theorem toCnf_leaf_false :
    (DecisionTree.leaf (inputCount := inputCount) false).toCnf = ([[]] : Cnf inputCount) := rfl

/-- DNF 范形与原判定树求值相同。 -/
theorem evaluate_toDnf (tree : DecisionTree inputCount)
    (values : Fin inputCount → Bool) :
    tree.toDnf.evaluate values = tree.evaluate values := by
  induction tree with
  | leaf value =>
      cases value
      · simp [toDnf]
      · simp [toDnf]
  | node index zeroBranch oneBranch zeroHypothesis oneHypothesis =>
      rw [toDnf, Dnf.evaluate_append, Dnf.evaluate_map_cons, Dnf.evaluate_map_cons,
        zeroHypothesis, oneHypothesis]
      rw [DecisionTree.evaluate_node]
      by_cases branching : values index = true
      · rw [if_pos branching]
        have falseEvaluation : (⟨index, false⟩ : Literal inputCount).evaluate values = false := by
          unfold Literal.evaluate
          rw [branching]
          rfl
        have trueEvaluation : (⟨index, true⟩ : Literal inputCount).evaluate values = true := by
          unfold Literal.evaluate
          rw [branching]
          rfl
        rw [falseEvaluation, trueEvaluation]
        simp
      · have falseBranch : values index = false := by
          cases value : values index <;> simp_all
        rw [if_neg branching]
        have falseEvaluation : (⟨index, false⟩ : Literal inputCount).evaluate values = true := by
          unfold Literal.evaluate
          rw [falseBranch]
          rfl
        have trueEvaluation : (⟨index, true⟩ : Literal inputCount).evaluate values = false := by
          unfold Literal.evaluate
          rw [falseBranch]
          rfl
        rw [falseEvaluation, trueEvaluation]
        simp

/-- CNF 范形与原判定树求值相同。 -/
theorem evaluate_toCnf (tree : DecisionTree inputCount)
    (values : Fin inputCount → Bool) :
    tree.toCnf.evaluate values = tree.evaluate values := by
  induction tree with
  | leaf value =>
      cases value
      · simp [toCnf]
      · simp [toCnf]
  | node index zeroBranch oneBranch zeroHypothesis oneHypothesis =>
      rw [toCnf, Cnf.evaluate_append, Cnf.evaluate_map_cons, Cnf.evaluate_map_cons,
        zeroHypothesis, oneHypothesis]
      rw [DecisionTree.evaluate_node]
      by_cases branching : values index = true
      · rw [if_pos branching]
        have falseEvaluation : (⟨index, false⟩ : Literal inputCount).evaluate values = false := by
          unfold Literal.evaluate
          rw [branching]
          rfl
        have trueEvaluation : (⟨index, true⟩ : Literal inputCount).evaluate values = true := by
          unfold Literal.evaluate
          rw [branching]
          rfl
        rw [falseEvaluation, trueEvaluation]
        simp
      · have falseBranch : values index = false := by
          cases value : values index <;> simp_all
        rw [if_neg branching]
        have falseEvaluation : (⟨index, false⟩ : Literal inputCount).evaluate values = true := by
          unfold Literal.evaluate
          rw [falseBranch]
          rfl
        have trueEvaluation : (⟨index, true⟩ : Literal inputCount).evaluate values = false := by
          unfold Literal.evaluate
          rw [falseBranch]
          rfl
        rw [falseEvaluation, trueEvaluation]
        simp

/-- DNF 范形中每个项的长度不超过判定树高度。 -/
theorem length_le_height_of_mem_toDnf (tree : DecisionTree inputCount) :
    ∀ {term : Term inputCount}, term ∈ tree.toDnf → term.length ≤ tree.height := by
  induction tree with
  | leaf value =>
      intro term member
      cases value with
      | false => simp [toDnf] at member
      | true =>
          simp only [toDnf, List.mem_singleton] at member
          subst member
          simp
  | node index zeroBranch oneBranch zeroHypothesis oneHypothesis =>
      intro term member
      rw [toDnf, List.mem_append] at member
      rw [DecisionTree.height_node]
      rcases member with member | member
      · obtain ⟨original, originalMember, equality⟩ := List.mem_map.mp member
        have bound := zeroHypothesis originalMember
        rw [← equality]
        simp only [List.length_cons]
        omega
      · obtain ⟨original, originalMember, equality⟩ := List.mem_map.mp member
        have bound := oneHypothesis originalMember
        rw [← equality]
        simp only [List.length_cons]
        omega

/-- CNF 范形中每个子句的长度不超过判定树高度。 -/
theorem length_le_height_of_mem_toCnf (tree : DecisionTree inputCount) :
    ∀ {clause : Term inputCount}, clause ∈ tree.toCnf → clause.length ≤ tree.height := by
  induction tree with
  | leaf value =>
      intro clause member
      cases value with
      | false =>
          simp only [toCnf, List.mem_singleton] at member
          subst member
          simp
      | true => simp [toCnf] at member
  | node index zeroBranch oneBranch zeroHypothesis oneHypothesis =>
      intro clause member
      rw [toCnf, List.mem_append] at member
      rw [DecisionTree.height_node]
      rcases member with member | member
      · obtain ⟨original, originalMember, equality⟩ := List.mem_map.mp member
        have bound := zeroHypothesis originalMember
        rw [← equality]
        simp only [List.length_cons]
        omega
      · obtain ⟨original, originalMember, equality⟩ := List.mem_map.mp member
        have bound := oneHypothesis originalMember
        rw [← equality]
        simp only [List.length_cons]
        omega

end DecisionTree

end DeltaCircuit.BooleanComplexity
