/-
# DNF 限制与判定树

本文件在既有 DNF / 文字定义之上补充：

* 文字的布尔求值与 `Holds` 的对应；
* 部分赋值对项与 DNF 的化简（`restrictAt`）及其求值正确性；
* 判定树（decision tree）与高度；
* DNF 的规范判定树（canonical decision tree），按“首个未失效项的首个文字”
  逐个查询变量；
* 规范判定树的求值正确性与高度上界。

规范判定树是 Switching Lemma 的组合核心：随机限制后若它的高度小于
自由变量数，则限制后的 DNF 无法计算 PARITY。
-/
import DeltaCircuitBooleanComplexity.DnfParityLowerBound
import Mathlib.Data.List.Basic

namespace DeltaCircuit.BooleanComplexity

namespace Literal

variable {inputCount : Nat}

/-- 文字的布尔求值。 -/
def evaluate (literal : Literal inputCount) (values : Fin inputCount → Bool) : Bool :=
  values literal.index == literal.value

@[simp] theorem evaluate_eq_true_iff (literal : Literal inputCount)
    (values : Fin inputCount → Bool) :
    literal.evaluate values = true ↔ literal.Holds values := by
  unfold evaluate Literal.Holds
  rw [beq_iff_eq]

end Literal

namespace Term

variable {inputCount : Nat}

/-- 项的布尔求值：所有文字同时成立。 -/
def evaluate (term : Term inputCount) (values : Fin inputCount → Bool) : Bool :=
  term.all fun literal => literal.evaluate values

@[simp] theorem evaluate_nil (values : Fin inputCount → Bool) :
    evaluate (inputCount := inputCount) [] values = true := rfl

@[simp] theorem evaluate_cons (literal : Literal inputCount) (rest : Term inputCount)
    (values : Fin inputCount → Bool) :
    evaluate (literal :: rest) values =
      (literal.evaluate values && evaluate rest values) := rfl

theorem evaluate_eq_true_iff (term : Term inputCount)
    (values : Fin inputCount → Bool) :
    term.evaluate values = true ↔ term.Holds values := by
  induction term with
  | nil => simp [Term.Holds]
  | cons literal rest inductionHypothesis =>
      rw [evaluate_cons, Bool.and_eq_true, Literal.evaluate_eq_true_iff,
        inductionHypothesis]
      simp [Term.Holds]

end Term

namespace Dnf

variable {inputCount : Nat}

/-- DNF 的布尔求值：至少一个项成立。 -/
def evaluate (dnf : Dnf inputCount) (values : Fin inputCount → Bool) : Bool :=
  dnf.any fun term => term.evaluate values

@[simp] theorem evaluate_nil (values : Fin inputCount → Bool) :
    evaluate (inputCount := inputCount) [] values = false := rfl

@[simp] theorem evaluate_cons (term : Term inputCount) (rest : Dnf inputCount)
    (values : Fin inputCount → Bool) :
    evaluate (term :: rest) values =
      (term.evaluate values || evaluate rest values) := rfl

theorem evaluate_eq_true_iff (dnf : Dnf inputCount)
    (values : Fin inputCount → Bool) :
    dnf.evaluate values = true ↔ dnf.Accepts values := by
  induction dnf with
  | nil => simp [Dnf.Accepts]
  | cons term rest inductionHypothesis =>
      rw [evaluate_cons, Bool.or_eq_true, Term.evaluate_eq_true_iff,
        inductionHypothesis]
      constructor
      · intro accepted
        rcases accepted with holds | accepted
        · exact ⟨term, List.mem_cons_self .., holds⟩
        · obtain ⟨chosen, member, chosenHolds⟩ := accepted
          exact ⟨chosen, List.mem_cons_of_mem _ member, chosenHolds⟩
      · intro accepted
        obtain ⟨chosen, member, chosenHolds⟩ := accepted
        rcases List.mem_cons.mp member with same | later
        · subst same
          exact Or.inl chosenHolds
        · exact Or.inr ⟨chosen, later, chosenHolds⟩

end Dnf

/-- 部分赋值的全赋值延拓：固定变量取固定值，自由变量取外部赋值。 -/
def Restriction.extend {inputCount : Nat} (restriction : Fin inputCount → Option Bool)
    (values : Fin inputCount → Bool) : Fin inputCount → Bool :=
  fun index =>
    match restriction index with
    | some value => value
    | none => values index

/-- 单变量限制。 -/
def Restriction.singleton {inputCount : Nat} (index : Fin inputCount) (value : Bool) :
    Fin inputCount → Option Bool :=
  fun position => if position = index then some value else none

@[simp] theorem Restriction.singleton_same {inputCount : Nat}
    (index : Fin inputCount) (value : Bool) :
    Restriction.singleton index value index = some value := by
  simp [Restriction.singleton]

theorem Restriction.singleton_other {inputCount : Nat}
    (index position : Fin inputCount) (value : Bool) (different : position ≠ index) :
    Restriction.singleton index value position = none := by
  simp [Restriction.singleton, different]

/-- 单变量限制的延拓等同于单点更新。 -/
theorem Restriction.extend_singleton {inputCount : Nat}
    (index : Fin inputCount) (value : Bool) (values : Fin inputCount → Bool) :
    Restriction.extend (Restriction.singleton index value) values =
      Function.update values index value := by
  funext position
  by_cases same : position = index
  · subst same
    simp [Restriction.extend, Restriction.singleton]
  · simp [Restriction.extend, Restriction.singleton, same, Function.update]

/-- 若单变量限制赋的值与外部赋值一致，则延拓不改变外部赋值。 -/
@[simp] theorem Restriction.extend_singleton_self {inputCount : Nat}
    (index : Fin inputCount) (values : Fin inputCount → Bool) :
    Restriction.extend (Restriction.singleton index (values index)) values = values := by
  funext position
  by_cases same : position = index
  · subst same
    simp [Restriction.extend, Restriction.singleton]
  · simp [Restriction.extend, Restriction.singleton, same]

namespace Literal

variable {inputCount : Nat}

/-- 自由变量上的文字求值不受延拓影响。 -/
theorem evaluate_extend_none (restriction : Fin inputCount → Option Bool)
    (literal : Literal inputCount) (values : Fin inputCount → Bool)
    (marked : restriction literal.index = none) :
    literal.evaluate (Restriction.extend restriction values) = literal.evaluate values := by
  unfold Literal.evaluate Restriction.extend
  rw [marked]

/-- 固定变量上的文字求值由固定值决定。 -/
theorem evaluate_extend_some (restriction : Fin inputCount → Option Bool)
    (literal : Literal inputCount) (values : Fin inputCount → Bool) (value : Bool)
    (marked : restriction literal.index = some value) :
    literal.evaluate (Restriction.extend restriction values) = (value == literal.value) := by
  unfold Literal.evaluate Restriction.extend
  rw [marked]

end Literal

namespace Term

variable {inputCount : Nat}

/-- 按部分赋值化简项：被满足的文字删除，被否定的项变为 `none`。 -/
def restrictAt (restriction : Fin inputCount → Option Bool) :
    Term inputCount → Option (Term inputCount)
  | [] => some []
  | literal :: rest =>
      match restriction literal.index with
      | none => Option.map (literal :: ·) (restrictAt restriction rest)
      | some value =>
          if value = literal.value then restrictAt restriction rest else none

/-- 化简成功的项保持求值。 -/
theorem evaluate_restrictAt_some (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) :
    ∀ {restricted : Term inputCount},
      restrictAt restriction term = some restricted →
      ∀ values : Fin inputCount → Bool,
        restricted.evaluate values = term.evaluate (Restriction.extend restriction values) := by
  induction term with
  | nil =>
      intro restricted simplified values
      simp only [restrictAt, Option.some.injEq] at simplified
      subst simplified
      simp
  | cons literal rest inductionHypothesis =>
      intro restricted simplified values
      unfold restrictAt at simplified
      cases marked : restriction literal.index with
      | none =>
          rw [marked] at simplified
          dsimp only at simplified
          cases tailSimplified : restrictAt restriction rest with
          | none =>
              rw [tailSimplified] at simplified
              simp at simplified
          | some tail =>
              rw [tailSimplified] at simplified
              have restrictedEquality : restricted = literal :: tail :=
                (Option.some.inj simplified).symm
              rw [restrictedEquality, evaluate_cons, evaluate_cons,
                inductionHypothesis tailSimplified values,
                Literal.evaluate_extend_none restriction literal values marked]
      | some value =>
          rw [marked] at simplified
          dsimp only at simplified
          by_cases same : value = literal.value
          · rw [if_pos same] at simplified
            rw [inductionHypothesis simplified values, evaluate_cons,
              Literal.evaluate_extend_some restriction literal values value marked,
              same]
            simp
          · rw [if_neg same] at simplified
            simp at simplified

/-- 化简失败的项在全赋值延拓下为假。 -/
theorem evaluate_restrictAt_none (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) :
    restrictAt restriction term = none →
      ∀ values : Fin inputCount → Bool,
        term.evaluate (Restriction.extend restriction values) = false := by
  induction term with
  | nil => intro simplified values; simp [restrictAt] at simplified
  | cons literal rest inductionHypothesis =>
      intro simplified values
      unfold restrictAt at simplified
      cases marked : restriction literal.index with
      | none =>
          rw [marked] at simplified
          dsimp only at simplified
          cases tailSimplified : restrictAt restriction rest with
          | none =>
              rw [tailSimplified] at simplified
              rw [evaluate_cons, inductionHypothesis tailSimplified values]
              simp
          | some tail =>
              rw [tailSimplified] at simplified
              simp at simplified
      | some value =>
          rw [marked] at simplified
          dsimp only at simplified
          by_cases same : value = literal.value
          · rw [if_pos same] at simplified
            rw [evaluate_cons, inductionHypothesis simplified values,
              Literal.evaluate_extend_some restriction literal values value marked,
              same]
            simp
          · rw [if_neg same] at simplified
            rw [evaluate_cons,
              Literal.evaluate_extend_some restriction literal values value marked]
            simp [same]

/-- 化简后的项长度不超过原长度。 -/
theorem length_restrictAt_some_le (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) :
    ∀ {restricted : Term inputCount},
      restrictAt restriction term = some restricted → restricted.length ≤ term.length := by
  induction term with
  | nil =>
      intro restricted simplified
      simp only [restrictAt, Option.some.injEq] at simplified
      subst simplified
      simp
  | cons literal rest inductionHypothesis =>
      intro restricted simplified
      unfold restrictAt at simplified
      cases marked : restriction literal.index with
      | none =>
          rw [marked] at simplified
          dsimp only at simplified
          cases tailSimplified : restrictAt restriction rest with
          | none =>
              rw [tailSimplified] at simplified
              simp at simplified
          | some tail =>
              rw [tailSimplified] at simplified
              have restrictedEquality : restricted = literal :: tail :=
                (Option.some.inj simplified).symm
              rw [restrictedEquality]
              simp only [List.length_cons]
              have tailBound := inductionHypothesis tailSimplified
              omega
      | some value =>
          rw [marked] at simplified
          dsimp only at simplified
          by_cases same : value = literal.value
          · rw [if_pos same] at simplified
            have tailBound := inductionHypothesis simplified
            simp only [List.length_cons]
            omega
          · rw [if_neg same] at simplified
            simp at simplified

end Term

namespace Dnf

variable {inputCount : Nat}

/-- 按部分赋值化简 DNF：失效项删除，被满足的项使整体变为常量真 `[[]]`。 -/
def restrictAt (restriction : Fin inputCount → Option Bool) :
    Dnf inputCount → Dnf inputCount
  | [] => []
  | term :: rest =>
      match Term.restrictAt restriction term with
      | none => restrictAt restriction rest
      | some [] => [[]]
      | some restricted => restricted :: restrictAt restriction rest

@[simp] theorem restrictAt_nil (restriction : Fin inputCount → Option Bool) :
    restrictAt restriction (inputCount := inputCount) [] = [] := rfl

/-- 限制后的 DNF 与全赋值延拓求值相同。 -/
theorem evaluate_restrictAt (restriction : Fin inputCount → Option Bool)
    (dnf : Dnf inputCount) :
    ∀ values : Fin inputCount → Bool,
      (restrictAt restriction dnf).evaluate values =
        dnf.evaluate (Restriction.extend restriction values) := by
  induction dnf with
  | nil => intro values; rfl
  | cons term rest inductionHypothesis =>
      intro values
      unfold restrictAt
      cases simplified : Term.restrictAt restriction term with
      | none =>
          have termFalse := Term.evaluate_restrictAt_none restriction term simplified values
          rw [inductionHypothesis values]
          simp [termFalse]
      | some restricted =>
          cases restricted with
          | nil =>
              have termTrue := Term.evaluate_restrictAt_some restriction term simplified values
              have termTrueValue : term.evaluate (Restriction.extend restriction values) = true := by
                rw [← termTrue]
                rfl
              rw [evaluate_cons]
              simp [termTrueValue]
          | cons literal lits =>
              have termEvaluation := Term.evaluate_restrictAt_some restriction term simplified values
              rw [evaluate_cons, evaluate_cons, termEvaluation,
                inductionHypothesis values]

/-- DNF 中文字总数。 -/
def totalLiterals : Dnf inputCount → Nat
  | [] => 0
  | term :: rest => term.length + totalLiterals rest

/-- DNF 化简不会增加文字总数。 -/
theorem totalLiterals_restrictAt_le (restriction : Fin inputCount → Option Bool)
    (dnf : Dnf inputCount) :
    Dnf.totalLiterals (restrictAt restriction dnf) ≤ Dnf.totalLiterals dnf := by
  induction dnf with
  | nil => simp [restrictAt, totalLiterals]
  | cons term rest inductionHypothesis =>
      unfold restrictAt
      cases simplified : Term.restrictAt restriction term with
      | none =>
          simp only [Dnf.totalLiterals]
          have tailBound := inductionHypothesis
          omega
      | some restricted =>
          cases restricted with
          | nil =>
              simp [Dnf.totalLiterals]
          | cons literal lits =>
              have termBound := Term.length_restrictAt_some_le restriction term simplified
              simp only [Dnf.totalLiterals]
              have tailBound := inductionHypothesis
              omega

/-- 首项被首个文字的变量限制后，文字总数严格下降。 -/
theorem totalLiterals_restrictAt_singleton_lt (literal : Literal inputCount)
    (lits : Term inputCount) (rest : Dnf inputCount) (value : Bool) :
    Dnf.totalLiterals (restrictAt (Restriction.singleton literal.index value)
        ((literal :: lits) :: rest)) <
      Dnf.totalLiterals ((literal :: lits) :: rest) := by
  have headStep : ∀ {restricted : Term inputCount},
      Term.restrictAt (Restriction.singleton literal.index value)
          (literal :: lits) = some restricted →
        restricted.length ≤ lits.length := by
    intro restricted simplified
    unfold Term.restrictAt at simplified
    rw [Restriction.singleton_same] at simplified
    dsimp only at simplified
    by_cases same : value = literal.value
    · rw [if_pos same] at simplified
      exact Term.length_restrictAt_some_le _ lits simplified
    · rw [if_neg same] at simplified
      simp at simplified
  unfold Dnf.restrictAt
  cases simplified : Term.restrictAt (Restriction.singleton literal.index value)
      (literal :: lits) with
  | none =>
      simp only [Dnf.totalLiterals, List.length_cons]
      have tailBound := totalLiterals_restrictAt_le
        (Restriction.singleton literal.index value) rest
      omega
  | some restricted =>
      cases restricted with
      | nil =>
          simp only [Dnf.totalLiterals, List.length_nil, Nat.zero_add, List.length_cons]
          omega
      | cons head tail =>
          have lengthBound := headStep simplified
          have tailBound := totalLiterals_restrictAt_le
            (Restriction.singleton literal.index value) rest
          simp only [Dnf.totalLiterals, List.length_cons] at lengthBound tailBound ⊢
          omega

end Dnf

/-- 判定树。 -/
inductive DecisionTree (inputCount : Nat) where
  | leaf (value : Bool)
  | node (index : Fin inputCount)
      (zeroBranch : DecisionTree inputCount) (oneBranch : DecisionTree inputCount)

namespace DecisionTree

variable {inputCount : Nat}

/-- 判定树求值。 -/
def evaluate : DecisionTree inputCount → (Fin inputCount → Bool) → Bool
  | .leaf value, _ => value
  | .node index zeroBranch oneBranch, values =>
      if values index then evaluate oneBranch values else evaluate zeroBranch values

/-- 判定树高度。 -/
def height : DecisionTree inputCount → Nat
  | .leaf _ => 0
  | .node _ zeroBranch oneBranch => 1 + max (height zeroBranch) (height oneBranch)

@[simp] theorem evaluate_leaf (value : Bool) (values : Fin inputCount → Bool) :
    evaluate (.leaf value) values = value := rfl

@[simp] theorem evaluate_node (index : Fin inputCount)
    (zeroBranch oneBranch : DecisionTree inputCount) (values : Fin inputCount → Bool) :
    evaluate (.node index zeroBranch oneBranch) values =
      if values index then evaluate oneBranch values else evaluate zeroBranch values := rfl

@[simp] theorem height_leaf (value : Bool) :
    height (inputCount := inputCount) (.leaf value) = 0 := rfl

@[simp] theorem height_node (index : Fin inputCount)
    (zeroBranch oneBranch : DecisionTree inputCount) :
    height (.node index zeroBranch oneBranch) =
      1 + max (height zeroBranch) (height oneBranch) := rfl

end DecisionTree

namespace Dnf

variable {inputCount : Nat}

/-- 带燃料的规范判定树：每步查询首个未失效项的首个文字。 -/
def canonicalTreeAux (fuel : Nat) (dnf : Dnf inputCount) : DecisionTree inputCount :=
  match fuel with
  | 0 => .leaf false
  | fuel + 1 =>
      match dnf with
      | [] => .leaf false
      | term :: rest =>
          match term with
          | [] => .leaf true
          | literal :: _ =>
              .node literal.index
                (canonicalTreeAux fuel
                  (restrictAt (Restriction.singleton literal.index false) (term :: rest)))
                (canonicalTreeAux fuel
                  (restrictAt (Restriction.singleton literal.index true) (term :: rest)))

/-- 规范判定树。 -/
def canonicalTree (dnf : Dnf inputCount) : DecisionTree inputCount :=
  canonicalTreeAux (dnf.totalLiterals + 1) dnf

/-- 规范判定树高度不超过燃料。 -/
theorem canonicalTreeAux_height_le (fuel : Nat) (dnf : Dnf inputCount) :
    (canonicalTreeAux fuel dnf).height ≤ fuel := by
  induction fuel generalizing dnf with
  | zero => simp [canonicalTreeAux]
  | succ fuel inductionHypothesis =>
      unfold canonicalTreeAux
      cases dnf with
      | nil => simp
      | cons term rest =>
          cases term with
          | nil => simp
          | cons literal lits =>
              rw [DecisionTree.height_node]
              have zeroBound := inductionHypothesis
                (restrictAt (Restriction.singleton literal.index false) ((literal :: lits) :: rest))
              have oneBound := inductionHypothesis
                (restrictAt (Restriction.singleton literal.index true) ((literal :: lits) :: rest))
              omega

/-- 燃料充足时规范判定树正确求值。 -/
theorem canonicalTreeAux_correct (fuel : Nat) (dnf : Dnf inputCount)
    (enough : Dnf.totalLiterals dnf < fuel) :
    ∀ values : Fin inputCount → Bool,
      (canonicalTreeAux fuel dnf).evaluate values = dnf.evaluate values := by
  induction fuel generalizing dnf with
  | zero => omega
  | succ fuel inductionHypothesis =>
      intro values
      unfold canonicalTreeAux
      cases dnf with
      | nil => simp
      | cons term rest =>
          cases term with
          | nil => simp
          | cons literal lits =>
              rw [DecisionTree.evaluate_node]
              have selectedSelf :
                  (canonicalTreeAux fuel
                    (restrictAt (Restriction.singleton literal.index (values literal.index))
                      ((literal :: lits) :: rest))).evaluate values =
                  Dnf.evaluate ((literal :: lits) :: rest) values := by
                have decreased := totalLiterals_restrictAt_singleton_lt literal lits rest
                  (values literal.index)
                have enoughRestricted : Dnf.totalLiterals
                    (restrictAt (Restriction.singleton literal.index (values literal.index))
                      ((literal :: lits) :: rest)) < fuel := by
                  omega
                rw [inductionHypothesis _ enoughRestricted values, evaluate_restrictAt,
                  Restriction.extend_singleton_self]
              by_cases branching : values literal.index = true
              · rw [if_pos branching]
                have selected := selectedSelf
                rwa [branching] at selected
              · have falseBranch : values literal.index = false := by
                  cases value : values literal.index <;> simp_all
                rw [if_neg branching]
                have selected := selectedSelf
                rwa [falseBranch] at selected

/-- 规范判定树正确求值。 -/
theorem canonicalTree_correct (dnf : Dnf inputCount)
    (values : Fin inputCount → Bool) :
    dnf.canonicalTree.evaluate values = dnf.evaluate values :=
  canonicalTreeAux_correct (dnf.totalLiterals + 1) dnf (by omega) values

/-- 规范判定树高度不超过文字总数加一。 -/
theorem canonicalTree_height_le (dnf : Dnf inputCount) :
    dnf.canonicalTree.height ≤ dnf.totalLiterals + 1 :=
  canonicalTreeAux_height_le (dnf.totalLiterals + 1) dnf

end Dnf

end DeltaCircuit.BooleanComplexity
