/-
# AC⁰ 公式模型

本文件固定无界扇入的德摩根公式：

* 叶子是输入比特；
* `not` 不增加深度；
* `and` / `or` 接受任意多个子公式。

给出语法、求值、深度、规模、输入集合，以及输入限制（部分赋值）下的
化简与求值一致性。这是随机限制 / Switching Lemma 论证的语义底座。

深度约定：空 `and` / `or` 是常量，深度为零；非空门的深度为一加上
子公式深度的最大值。这样限制操作不会增加深度。
-/
import DeltaCircuitBooleanComplexity.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

namespace DeltaCircuit.BooleanComplexity

/-- 无界扇入布尔公式（德摩根基底）。 -/
inductive Ac0Formula (inputCount : Nat) where
  | input (index : Fin inputCount)
  | not (child : Ac0Formula inputCount)
  | and (children : List (Ac0Formula inputCount))
  | or (children : List (Ac0Formula inputCount))

namespace Ac0Formula

variable {inputCount : Nat}

/-! ## 求值 -/

mutual
  /-- 公式求值。 -/
  def evaluate : Ac0Formula inputCount → (Fin inputCount → Bool) → Bool
    | .input index, values => values index
    | .not child, values => !(evaluate child values)
    | .and children, values => evaluateAll children values
    | .or children, values => evaluateAny children values

  /-- 子公式列表的合取求值。 -/
  def evaluateAll : List (Ac0Formula inputCount) → (Fin inputCount → Bool) → Bool
    | [], _ => true
    | child :: children, values => evaluate child values && evaluateAll children values

  /-- 子公式列表的析取求值。 -/
  def evaluateAny : List (Ac0Formula inputCount) → (Fin inputCount → Bool) → Bool
    | [], _ => false
    | child :: children, values => evaluate child values || evaluateAny children values
end

@[simp] theorem evaluate_input (index : Fin inputCount) (values : Fin inputCount → Bool) :
    evaluate (.input index) values = values index := rfl

@[simp] theorem evaluate_not (child : Ac0Formula inputCount) (values : Fin inputCount → Bool) :
    evaluate (.not child) values = !(evaluate child values) := rfl

@[simp] theorem evaluate_and (children : List (Ac0Formula inputCount))
    (values : Fin inputCount → Bool) :
    evaluate (.and children) values = evaluateAll children values := rfl

@[simp] theorem evaluate_or (children : List (Ac0Formula inputCount))
    (values : Fin inputCount → Bool) :
    evaluate (.or children) values = evaluateAny children values := rfl

@[simp] theorem evaluateAll_nil (values : Fin inputCount → Bool) :
    evaluateAll (inputCount := inputCount) [] values = true := rfl

@[simp] theorem evaluateAll_cons (child : Ac0Formula inputCount)
    (children : List (Ac0Formula inputCount)) (values : Fin inputCount → Bool) :
    evaluateAll (child :: children) values =
      (evaluate child values && evaluateAll children values) := rfl

@[simp] theorem evaluateAny_nil (values : Fin inputCount → Bool) :
    evaluateAny (inputCount := inputCount) [] values = false := rfl

@[simp] theorem evaluateAny_cons (child : Ac0Formula inputCount)
    (children : List (Ac0Formula inputCount)) (values : Fin inputCount → Bool) :
    evaluateAny (child :: children) values =
      (evaluate child values || evaluateAny children values) := rfl

/-- 恒真常量公式。 -/
def constantTrue : Ac0Formula inputCount := .and []

/-- 恒假常量公式。 -/
def constantFalse : Ac0Formula inputCount := .or []

@[simp] theorem evaluate_constantTrue (values : Fin inputCount → Bool) :
    evaluate (inputCount := inputCount) constantTrue values = true := rfl

@[simp] theorem evaluate_constantFalse (values : Fin inputCount → Bool) :
    evaluate (inputCount := inputCount) constantFalse values = false := rfl

/-- 识别语法常量：空合取为真，空析取为假，常量的否定仍是常量。 -/
def constantValue : Ac0Formula inputCount → Option Bool
  | .and [] => some true
  | .or [] => some false
  | .not child => (constantValue child).map Bool.not
  | _ => none

@[simp] theorem constantValue_input (index : Fin inputCount) :
    constantValue (.input index) = none := rfl

@[simp] theorem constantValue_and_nil :
    constantValue (inputCount := inputCount) (.and []) = some true := rfl

@[simp] theorem constantValue_or_nil :
    constantValue (inputCount := inputCount) (.or []) = some false := rfl

@[simp] theorem constantValue_and_cons (child : Ac0Formula inputCount)
    (children : List (Ac0Formula inputCount)) :
    constantValue (.and (child :: children)) = none := rfl

@[simp] theorem constantValue_or_cons (child : Ac0Formula inputCount)
    (children : List (Ac0Formula inputCount)) :
    constantValue (.or (child :: children)) = none := rfl

@[simp] theorem constantValue_not (child : Ac0Formula inputCount) :
    constantValue (.not child) = (constantValue child).map Bool.not := rfl

/-- 语法常量在其标记的真值上求值。 -/
theorem evaluate_eq_of_constantValue (formula : Ac0Formula inputCount) :
    ∀ {value : Bool} (values : Fin inputCount → Bool),
      constantValue formula = some value → evaluate formula values = value := by
  induction formula using Ac0Formula.recOn (motive_2 := fun _ => True) with
  | input index =>
      intro value values marked
      simp at marked
  | «not» child inductionHypothesis =>
      intro value values marked
      cases childMarked : constantValue child with
      | none =>
          rw [constantValue_not, childMarked] at marked
          simp at marked
      | some inner =>
          rw [constantValue_not, childMarked] at marked
          simp only [Option.map_some] at marked
          rw [evaluate_not, inductionHypothesis values childMarked]
          exact Option.some.inj marked
  | «and» children =>
      intro value values marked
      cases children with
      | nil =>
          simp only [constantValue_and_nil, Option.some.injEq] at marked
          subst marked
          rfl
      | cons child children =>
          simp at marked
  | «or» children =>
      intro value values marked
      cases children with
      | nil =>
          simp only [constantValue_or_nil, Option.some.injEq] at marked
          subst marked
          rfl
      | cons child children =>
          simp at marked
  | nil => trivial
  | cons head tail headHypothesis tailHypothesis => trivial

/-! ## 深度与规模 -/

mutual
  /-- 公式深度；常量深度为零。 -/
  def depth : Ac0Formula inputCount → Nat
    | .input _ => 0
    | .not child => depth child
    | .and children => depthChildren children
    | .or children => depthChildren children

  /-- 子公式列表的深度：非空门的深度是一加子公式深度最大值。 -/
  def depthChildren : List (Ac0Formula inputCount) → Nat
    | [] => 0
    | child :: children => max (1 + depth child) (depthChildren children)
end

mutual
  /-- 公式规模：节点数。 -/
  def size : Ac0Formula inputCount → Nat
    | .input _ => 1
    | .not child => 1 + size child
    | .and children => 1 + sizeChildren children
    | .or children => 1 + sizeChildren children

  /-- 子公式列表的总规模。 -/
  def sizeChildren : List (Ac0Formula inputCount) → Nat
    | [] => 0
    | child :: children => size child + sizeChildren children
end

/-! ## 输入集合 -/

mutual
  /-- 公式语法上出现的全部输入。 -/
  def inputVariables : Ac0Formula inputCount → Finset (Fin inputCount)
    | .input index => {index}
    | .not child => inputVariables child
    | .and children => inputVariablesChildren children
    | .or children => inputVariablesChildren children

  /-- 子公式列表出现的全部输入。 -/
  def inputVariablesChildren : List (Ac0Formula inputCount) → Finset (Fin inputCount)
    | [] => ∅
    | child :: children => inputVariables child ∪ inputVariablesChildren children
end

/-- 两个赋值在指定输入集合上一致。 -/
def AgreeOn (values other : Fin inputCount → Bool)
    (indices : Finset (Fin inputCount)) : Prop :=
  ∀ index ∈ indices, values index = other index

/-- 公式只依赖其输入集合上的取值。 -/
theorem evaluate_congr :
    ∀ (formula : Ac0Formula inputCount) {values other : Fin inputCount → Bool},
      AgreeOn values other formula.inputVariables →
      evaluate formula values = evaluate formula other := by
  intro formula
  refine Ac0Formula.recOn
    (motive_1 := fun formula => ∀ {values other : Fin inputCount → Bool},
      AgreeOn values other formula.inputVariables →
      evaluate formula values = evaluate formula other)
    (motive_2 := fun children => ∀ {values other : Fin inputCount → Bool},
      AgreeOn values other (inputVariablesChildren children) →
      (evaluateAll children values = evaluateAll children other) ∧
      (evaluateAny children values = evaluateAny children other))
    formula ?_ ?_ ?_ ?_ ?_ ?_
  · intro index values other agreement
    exact agreement index (Finset.mem_singleton_self index)
  · intro child inductionHypothesis values other agreement
    rw [evaluate_not, evaluate_not, inductionHypothesis agreement]
  · intro children inductionHypothesis values other agreement
    exact (inductionHypothesis agreement).1
  · intro children inductionHypothesis values other agreement
    exact (inductionHypothesis agreement).2
  · intro values other agreement
    exact ⟨rfl, rfl⟩
  · intro head tail headHypothesis tailHypothesis values other agreement
    have headAgreement : AgreeOn values other head.inputVariables :=
      fun index member => agreement index (Finset.mem_union_left _ member)
    have tailAgreement : AgreeOn values other (inputVariablesChildren tail) :=
      fun index member => agreement index (Finset.mem_union_right _ member)
    exact ⟨by
        rw [evaluateAll_cons, evaluateAll_cons, headHypothesis headAgreement,
          (tailHypothesis tailAgreement).1],
      by
        rw [evaluateAny_cons, evaluateAny_cons, headHypothesis headAgreement,
          (tailHypothesis tailAgreement).2]⟩

/-! ## 输入限制 -/

/-- 部分赋值：`none` 表示自由，`some` 表示固定。 -/
abbrev Restriction (inputCount : Nat) := Fin inputCount → Option Bool

namespace Restriction

variable {inputCount : Nat}

/-- 全赋值与部分赋值相容。 -/
def Consistent (restriction : Restriction inputCount)
    (values : Fin inputCount → Bool) : Prop :=
  ∀ index value, restriction index = some value → values index = value

end Restriction

/-- 合取门化简：`none` 表示门被固定为假，`some` 是去掉常量真子式后的列表。 -/
def simplifyAndList :
    List (Ac0Formula inputCount) → Option (List (Ac0Formula inputCount))
  | [] => some []
  | child :: children =>
      match constantValue child with
      | some true => simplifyAndList children
      | some false => none
      | none =>
          match simplifyAndList children with
          | none => none
          | some rest => some (child :: rest)

/-- 析取门化简：`none` 表示门被固定为真。 -/
def simplifyOrList :
    List (Ac0Formula inputCount) → Option (List (Ac0Formula inputCount))
  | [] => some []
  | child :: children =>
      match constantValue child with
      | some true => none
      | some false => simplifyOrList children
      | none =>
          match simplifyOrList children with
          | none => none
          | some rest => some (child :: rest)

@[simp] theorem simplifyAndList_nil :
    simplifyAndList (inputCount := inputCount) [] = some [] := rfl

theorem simplifyAndList_cons_of_constantValue_true {child : Ac0Formula inputCount}
    {children : List (Ac0Formula inputCount)} (marked : constantValue child = some true) :
    simplifyAndList (child :: children) = simplifyAndList children := by
  simp [simplifyAndList, marked]

theorem simplifyAndList_cons_of_constantValue_false {child : Ac0Formula inputCount}
    {children : List (Ac0Formula inputCount)} (marked : constantValue child = some false) :
    simplifyAndList (child :: children) = none := by
  simp [simplifyAndList, marked]

theorem simplifyAndList_cons_none {child : Ac0Formula inputCount}
    {children : List (Ac0Formula inputCount)} (marked : constantValue child = none)
    (tail : simplifyAndList children = none) :
    simplifyAndList (child :: children) = none := by
  simp [simplifyAndList, marked, tail]

theorem simplifyAndList_cons_some {child : Ac0Formula inputCount}
    {children : List (Ac0Formula inputCount)} (marked : constantValue child = none)
    {tail : List (Ac0Formula inputCount)} (tailMarked : simplifyAndList children = some tail) :
    simplifyAndList (child :: children) = some (child :: tail) := by
  simp [simplifyAndList, marked, tailMarked]

@[simp] theorem simplifyOrList_nil :
    simplifyOrList (inputCount := inputCount) [] = some [] := rfl

theorem simplifyOrList_cons_of_constantValue_true {child : Ac0Formula inputCount}
    {children : List (Ac0Formula inputCount)} (marked : constantValue child = some true) :
    simplifyOrList (child :: children) = none := by
  simp [simplifyOrList, marked]

theorem simplifyOrList_cons_of_constantValue_false {child : Ac0Formula inputCount}
    {children : List (Ac0Formula inputCount)} (marked : constantValue child = some false) :
    simplifyOrList (child :: children) = simplifyOrList children := by
  simp [simplifyOrList, marked]

theorem simplifyOrList_cons_none {child : Ac0Formula inputCount}
    {children : List (Ac0Formula inputCount)} (marked : constantValue child = none)
    (tail : simplifyOrList children = none) :
    simplifyOrList (child :: children) = none := by
  simp [simplifyOrList, marked, tail]

theorem simplifyOrList_cons_some {child : Ac0Formula inputCount}
    {children : List (Ac0Formula inputCount)} (marked : constantValue child = none)
    {tail : List (Ac0Formula inputCount)} (tailMarked : simplifyOrList children = some tail) :
    simplifyOrList (child :: children) = some (child :: tail) := by
  simp [simplifyOrList, marked, tailMarked]

mutual
  /-- 按部分赋值限制公式并化简常量。 -/
  def restrictAt (restriction : Restriction inputCount) :
      Ac0Formula inputCount → Ac0Formula inputCount
    | .input index =>
        match restriction index with
        | none => .input index
        | some value => if value then constantTrue else constantFalse
    | .not child =>
        match constantValue (restrictAt restriction child) with
        | some true => constantFalse
        | some false => constantTrue
        | none => .not (restrictAt restriction child)
    | .and children =>
        match simplifyAndList (restrictList restriction children) with
        | none => constantFalse
        | some restricted => .and restricted
    | .or children =>
        match simplifyOrList (restrictList restriction children) with
        | none => constantTrue
        | some restricted => .or restricted

  /-- 限制子公式列表。 -/
  def restrictList (restriction : Restriction inputCount) :
      List (Ac0Formula inputCount) → List (Ac0Formula inputCount)
    | [] => []
    | child :: children =>
        restrictAt restriction child :: restrictList restriction children
end

@[simp] theorem restrictList_nil (restriction : Restriction inputCount) :
    restrictList restriction (inputCount := inputCount) [] = [] := rfl

@[simp] theorem restrictList_cons (restriction : Restriction inputCount)
    (child : Ac0Formula inputCount) (children : List (Ac0Formula inputCount)) :
    restrictList restriction (child :: children) =
      restrictAt restriction child :: restrictList restriction children := rfl

theorem restrictAt_input_none (restriction : Restriction inputCount)
    (index : Fin inputCount) (marked : restriction index = none) :
    restrictAt restriction (.input index) = .input index := by
  simp [restrictAt, marked]

theorem restrictAt_input_some_true (restriction : Restriction inputCount)
    (index : Fin inputCount) (marked : restriction index = some true) :
    restrictAt restriction (.input index) = constantTrue := by
  simp [restrictAt, marked]

theorem restrictAt_input_some_false (restriction : Restriction inputCount)
    (index : Fin inputCount) (marked : restriction index = some false) :
    restrictAt restriction (.input index) = constantFalse := by
  simp [restrictAt, marked]

theorem restrictAt_not_none (restriction : Restriction inputCount)
    (child : Ac0Formula inputCount)
    (marked : constantValue (restrictAt restriction child) = none) :
    restrictAt restriction (.not child) = .not (restrictAt restriction child) := by
  simp [restrictAt, marked]

theorem restrictAt_not_some_true (restriction : Restriction inputCount)
    (child : Ac0Formula inputCount)
    (marked : constantValue (restrictAt restriction child) = some true) :
    restrictAt restriction (.not child) = constantFalse := by
  simp [restrictAt, marked]

theorem restrictAt_not_some_false (restriction : Restriction inputCount)
    (child : Ac0Formula inputCount)
    (marked : constantValue (restrictAt restriction child) = some false) :
    restrictAt restriction (.not child) = constantTrue := by
  simp [restrictAt, marked]

theorem restrictAt_and_some (restriction : Restriction inputCount)
    (children : List (Ac0Formula inputCount)) {restricted : List (Ac0Formula inputCount)}
    (marked : simplifyAndList (restrictList restriction children) = some restricted) :
    restrictAt restriction (.and children) = .and restricted := by
  simp [restrictAt, marked]

theorem restrictAt_and_none (restriction : Restriction inputCount)
    (children : List (Ac0Formula inputCount))
    (marked : simplifyAndList (restrictList restriction children) = none) :
    restrictAt restriction (.and children) = constantFalse := by
  simp [restrictAt, marked]

theorem restrictAt_or_some (restriction : Restriction inputCount)
    (children : List (Ac0Formula inputCount)) {restricted : List (Ac0Formula inputCount)}
    (marked : simplifyOrList (restrictList restriction children) = some restricted) :
    restrictAt restriction (.or children) = .or restricted := by
  simp [restrictAt, marked]

theorem restrictAt_or_none (restriction : Restriction inputCount)
    (children : List (Ac0Formula inputCount))
    (marked : simplifyOrList (restrictList restriction children) = none) :
    restrictAt restriction (.or children) = constantTrue := by
  simp [restrictAt, marked]

/-! ## 化简的求值正确性 -/

/-- 合取化简成功时保持合取求值。 -/
theorem evaluateAll_of_simplifyAndList_some
    (children : List (Ac0Formula inputCount)) :
    ∀ {restricted : List (Ac0Formula inputCount)},
      simplifyAndList children = some restricted →
      ∀ values : Fin inputCount → Bool,
        evaluateAll restricted values = evaluateAll children values := by
  induction children with
  | nil =>
      intro restricted simplified values
      rw [simplifyAndList_nil, Option.some.injEq] at simplified
      rw [simplified]
  | cons child children inductionHypothesis =>
      intro restricted simplified values
      cases childMarked : constantValue child with
      | none =>
          cases tailMarked : simplifyAndList children with
          | none =>
              rw [simplifyAndList_cons_none childMarked tailMarked] at simplified
              simp at simplified
          | some tail =>
              rw [simplifyAndList_cons_some childMarked tailMarked] at simplified
              have restrictedEquality : restricted = child :: tail :=
                (Option.some.inj simplified).symm
              rw [restrictedEquality, evaluateAll_cons, evaluateAll_cons,
                inductionHypothesis tailMarked values]
      | some childValue =>
          cases childValue with
          | false =>
              rw [simplifyAndList_cons_of_constantValue_false childMarked] at simplified
              simp at simplified
          | true =>
              rw [simplifyAndList_cons_of_constantValue_true childMarked] at simplified
              rw [evaluateAll_cons,
                evaluate_eq_of_constantValue child values childMarked,
                inductionHypothesis simplified values]
              rfl

/-- 合取化简失败时合取求值为假。 -/
theorem evaluateAll_eq_false_of_simplifyAndList_none
    (children : List (Ac0Formula inputCount)) :
    simplifyAndList children = none →
      ∀ values : Fin inputCount → Bool, evaluateAll children values = false := by
  induction children with
  | nil =>
      intro simplified values
      rw [simplifyAndList_nil] at simplified
      simp at simplified
  | cons child children inductionHypothesis =>
      intro simplified values
      cases childMarked : constantValue child with
      | none =>
          cases tailMarked : simplifyAndList children with
          | none =>
              rw [simplifyAndList_cons_none childMarked tailMarked] at simplified
              rw [evaluateAll_cons, inductionHypothesis tailMarked values]
              simp
          | some tail =>
              rw [simplifyAndList_cons_some childMarked tailMarked] at simplified
              simp at simplified
      | some childValue =>
          cases childValue with
          | false =>
              rw [evaluateAll_cons,
                evaluate_eq_of_constantValue child values childMarked]
              simp
          | true =>
              rw [simplifyAndList_cons_of_constantValue_true childMarked] at simplified
              rw [evaluateAll_cons,
                evaluate_eq_of_constantValue child values childMarked,
                inductionHypothesis simplified values]
              simp

/-- 析取化简成功时保持析取求值。 -/
theorem evaluateAny_of_simplifyOrList_some
    (children : List (Ac0Formula inputCount)) :
    ∀ {restricted : List (Ac0Formula inputCount)},
      simplifyOrList children = some restricted →
      ∀ values : Fin inputCount → Bool,
        evaluateAny restricted values = evaluateAny children values := by
  induction children with
  | nil =>
      intro restricted simplified values
      rw [simplifyOrList_nil, Option.some.injEq] at simplified
      rw [simplified]
  | cons child children inductionHypothesis =>
      intro restricted simplified values
      cases childMarked : constantValue child with
      | none =>
          cases tailMarked : simplifyOrList children with
          | none =>
              rw [simplifyOrList_cons_none childMarked tailMarked] at simplified
              simp at simplified
          | some tail =>
              rw [simplifyOrList_cons_some childMarked tailMarked] at simplified
              have restrictedEquality : restricted = child :: tail :=
                (Option.some.inj simplified).symm
              rw [restrictedEquality, evaluateAny_cons, evaluateAny_cons,
                inductionHypothesis tailMarked values]
      | some childValue =>
          cases childValue with
          | false =>
              rw [simplifyOrList_cons_of_constantValue_false childMarked] at simplified
              rw [evaluateAny_cons,
                evaluate_eq_of_constantValue child values childMarked,
                inductionHypothesis simplified values]
              rfl
          | true =>
              rw [simplifyOrList_cons_of_constantValue_true childMarked] at simplified
              simp at simplified

/-- 析取化简失败时析取求值为真。 -/
theorem evaluateAny_eq_true_of_simplifyOrList_none
    (children : List (Ac0Formula inputCount)) :
    simplifyOrList children = none →
      ∀ values : Fin inputCount → Bool, evaluateAny children values = true := by
  induction children with
  | nil =>
      intro simplified values
      rw [simplifyOrList_nil] at simplified
      simp at simplified
  | cons child children inductionHypothesis =>
      intro simplified values
      cases childMarked : constantValue child with
      | none =>
          cases tailMarked : simplifyOrList children with
          | none =>
              rw [simplifyOrList_cons_none childMarked tailMarked] at simplified
              rw [evaluateAny_cons, inductionHypothesis tailMarked values]
              simp
          | some tail =>
              rw [simplifyOrList_cons_some childMarked tailMarked] at simplified
              simp at simplified
      | some childValue =>
          cases childValue with
          | false =>
              rw [simplifyOrList_cons_of_constantValue_false childMarked] at simplified
              rw [evaluateAny_cons,
                evaluate_eq_of_constantValue child values childMarked,
                inductionHypothesis simplified values]
              simp
          | true =>
              rw [evaluateAny_cons,
                evaluate_eq_of_constantValue child values childMarked]
              simp

/-! ## 限制的求值正确性 -/

/-- 相容全赋值下，限制公式与原子式求值相同（同时覆盖子列表的合取与析取）。 -/
theorem evaluate_restrictAt (restriction : Restriction inputCount) :
    ∀ (formula : Ac0Formula inputCount) {values : Fin inputCount → Bool},
      restriction.Consistent values →
      evaluate (restrictAt restriction formula) values = evaluate formula values := by
  intro formula
  refine Ac0Formula.recOn
    (motive_1 := fun formula => ∀ {values : Fin inputCount → Bool},
      restriction.Consistent values →
      evaluate (restrictAt restriction formula) values = evaluate formula values)
    (motive_2 := fun children => ∀ {values : Fin inputCount → Bool},
      restriction.Consistent values →
      (evaluateAll (restrictList restriction children) values =
          evaluateAll children values) ∧
      (evaluateAny (restrictList restriction children) values =
          evaluateAny children values))
    formula ?_ ?_ ?_ ?_ ?_ ?_
  · intro index values consistent
    cases marked : restriction index with
    | none =>
        rw [restrictAt_input_none restriction index marked, evaluate_input]
    | some value =>
        cases value with
        | false =>
            rw [restrictAt_input_some_false restriction index marked,
              evaluate_constantFalse, evaluate_input]
            rw [consistent index false marked]
        | true =>
            rw [restrictAt_input_some_true restriction index marked,
              evaluate_constantTrue, evaluate_input]
            rw [consistent index true marked]
  · intro child inductionHypothesis values consistent
    have childEvaluation := inductionHypothesis consistent
    cases childMarked : constantValue (restrictAt restriction child) with
    | none =>
        rw [restrictAt_not_none restriction child childMarked,
          evaluate_not, childEvaluation, evaluate_not]
    | some childValue =>
        cases childValue with
        | false =>
            rw [restrictAt_not_some_false restriction child childMarked,
              evaluate_constantTrue, evaluate_not]
            have childFalse : evaluate child values = false := by
              rw [← childEvaluation, evaluate_eq_of_constantValue _ values childMarked]
            rw [childFalse]
            rfl
        | true =>
            rw [restrictAt_not_some_true restriction child childMarked,
              evaluate_constantFalse, evaluate_not]
            have childTrue : evaluate child values = true := by
              rw [← childEvaluation, evaluate_eq_of_constantValue _ values childMarked]
            rw [childTrue]
            rfl
  · intro children inductionHypothesis values consistent
    have childrenFacts := inductionHypothesis consistent
    cases marked : simplifyAndList (restrictList restriction children) with
    | none =>
        rw [restrictAt_and_none restriction children marked, evaluate_constantFalse,
          evaluate_and]
        rw [← childrenFacts.1,
          evaluateAll_eq_false_of_simplifyAndList_none _ marked values]
    | some restricted =>
        rw [restrictAt_and_some restriction children marked, evaluate_and,
          evaluate_and]
        rw [evaluateAll_of_simplifyAndList_some _ marked values, childrenFacts.1]
  · intro children inductionHypothesis values consistent
    have childrenFacts := inductionHypothesis consistent
    cases marked : simplifyOrList (restrictList restriction children) with
    | none =>
        rw [restrictAt_or_none restriction children marked, evaluate_constantTrue,
          evaluate_or]
        rw [← childrenFacts.2,
          evaluateAny_eq_true_of_simplifyOrList_none _ marked values]
    | some restricted =>
        rw [restrictAt_or_some restriction children marked, evaluate_or,
          evaluate_or]
        rw [evaluateAny_of_simplifyOrList_some _ marked values, childrenFacts.2]
  · intro values consistent
    exact ⟨rfl, rfl⟩
  · intro head tail headHypothesis tailHypothesis values consistent
    have tailFacts := tailHypothesis consistent
    exact ⟨by
        rw [restrictList_cons, evaluateAll_cons, evaluateAll_cons,
          headHypothesis consistent, tailFacts.1],
      by
        rw [restrictList_cons, evaluateAny_cons, evaluateAny_cons,
          headHypothesis consistent, tailFacts.2]⟩

end Ac0Formula

end DeltaCircuit.BooleanComplexity
