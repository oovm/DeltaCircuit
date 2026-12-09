/-
# Switching Lemma：未否证的项与自由文字

计数式 Switching Lemma 的编码器沿“规范判定树的路径”走：
每一步查询当前首个未否证项的首个自由文字。

本文件提供这一层的组合工具：

* `Term.falsifiedBy`：项被部分赋值否证（某文字被固定为假）；
* `Term.freeWithPositions`：项在限制下的自由文字及其在项中的原始位置；
* `Dnf.firstLive`：首个未被否证的项；
* 首个未否证项的化简首项与自由文字位置之间的对应关系。
-/
import DeltaCircuitBooleanComplexity.SwitchingLemmaFreeVars

namespace DeltaCircuit.BooleanComplexity

namespace Bool

/-- 布尔变量不等于某值时，它等于该值的否定。 -/
theorem not_eq_of_ne {first second : Bool} (different : ¬ second = first) :
    (!first) = second := by
  cases first <;> cases second <;> simp_all

/-- 布尔值的否定不等于自身。 -/
theorem not_ne_self (value : Bool) : (!value) ≠ value := by
  cases value <;> simp

end Bool

namespace Term

variable {inputCount : Nat}

/-- 项是否被部分赋值否证：存在某文字被固定为假。 -/
def falsifiedBy (restriction : Fin inputCount → Option Bool) :
    Term inputCount → Bool
  | [] => false
  | literal :: rest =>
      (restriction literal.index == some (!literal.value)) || falsifiedBy restriction rest

/-- 项被否证。 -/
def FalsifiedBy (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) : Prop :=
  falsifiedBy restriction term = true

instance falsifiedByDecidable (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) : Decidable (FalsifiedBy restriction term) :=
  show Decidable (falsifiedBy restriction term = true) from inferInstance

theorem falsifiedBy_cons (restriction : Fin inputCount → Option Bool)
    (literal : Literal inputCount) (rest : Term inputCount) :
    falsifiedBy restriction (literal :: rest) =
      ((restriction literal.index == some (!literal.value)) ||
        falsifiedBy restriction rest) := rfl

theorem falsifiedBy_cons_eq_true_iff (restriction : Fin inputCount → Option Bool)
    (literal : Literal inputCount) (rest : Term inputCount) :
    falsifiedBy restriction (literal :: rest) = true ↔
      ((restriction literal.index == some (!literal.value)) = true ∨
        falsifiedBy restriction rest = true) := by
  rw [falsifiedBy_cons, Bool.or_eq_true]

theorem falsifiedBy_eq_true_iff (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) :
    falsifiedBy restriction term = true ↔
      ∃ literal ∈ term, restriction literal.index = some (!literal.value) := by
  induction term with
  | nil => simp [falsifiedBy]
  | cons literal rest inductionHypothesis =>
      rw [falsifiedBy_cons_eq_true_iff, beq_iff_eq, inductionHypothesis]
      constructor
      · rintro (same | ⟨found, member, marked⟩)
        · exact ⟨literal, List.mem_cons_self .., same⟩
        · exact ⟨found, List.mem_cons_of_mem _ member, marked⟩
      · rintro ⟨found, member, marked⟩
        rcases List.mem_cons.mp member with same | later
        · subst same
          exact Or.inl marked
        · exact Or.inr ⟨found, later, marked⟩

/-- 化简失败当且仅当项被否证。 -/
theorem restrictAt_none_iff_falsifiedBy (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) :
    restrictAt restriction term = none ↔ falsifiedBy restriction term = true := by
  induction term with
  | nil => simp [restrictAt, falsifiedBy]
  | cons literal rest inductionHypothesis =>
      unfold restrictAt
      cases marked : restriction literal.index with
      | none =>
          dsimp only
          have literalNotFalsified :
              (restriction literal.index == some (!literal.value)) = false := by
            rw [marked]
            rfl
          rw [falsifiedBy_cons_eq_true_iff, literalNotFalsified, Option.map_eq_none_iff,
            inductionHypothesis]
          simp
      | some value =>
          dsimp only
          by_cases same : value = literal.value
          · rw [if_pos same]
            have literalNotFalsified :
                (restriction literal.index == some (!literal.value)) = false := by
              rw [marked, ← same]
              cases value <;> simp
            rw [falsifiedBy_cons_eq_true_iff, literalNotFalsified]
            constructor
            · intro simplified
              exact Or.inr (inductionHypothesis.mp simplified)
            · intro combined
              rcases combined with impossible | falsified
              · exact absurd impossible (by simp)
              · exact inductionHypothesis.mpr falsified
          · rw [if_neg same]
            have literalFalsified :
                (restriction literal.index == some (!literal.value)) = true := by
              rw [marked]
              have equal : (!literal.value) = value := Bool.not_eq_of_ne same
              rw [equal]
              simp
            rw [falsifiedBy_cons_eq_true_iff, literalFalsified]
            exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩

/-- 首文字被固定为其反值时，项被否证。 -/
theorem falsifiedBy_cons_of_fixed (restriction : Fin inputCount → Option Bool)
    (literal : Literal inputCount) (rest : Term inputCount)
    (fixed : restriction literal.index = some (!literal.value)) :
    FalsifiedBy restriction (literal :: rest) := by
  rw [FalsifiedBy, falsifiedBy_cons_eq_true_iff]
  left
  rw [fixed]
  simp

/-- 尾部被否证时整项被否证。 -/
theorem falsifiedBy_cons_of_tail {restriction : Fin inputCount → Option Bool}
    {head : Literal inputCount} {tail : Term inputCount}
    (falsified : FalsifiedBy restriction tail) :
    FalsifiedBy restriction (head :: tail) := by
  rw [FalsifiedBy, falsifiedBy_cons_eq_true_iff]
  exact Or.inr falsified

/-- 否证在限制加强（更多变量被固定）下保持。 -/
theorem falsifiedBy_mono {first second : Fin inputCount → Option Bool}
    (strengthens : ∀ index value, first index = some value → second index = some value)
    {term : Term inputCount} (falsified : FalsifiedBy first term) :
    FalsifiedBy second term := by
  simp only [FalsifiedBy, falsifiedBy_eq_true_iff] at falsified ⊢
  obtain ⟨literal, member, fixed⟩ := falsified
  exact ⟨literal, member, strengthens literal.index (!literal.value) fixed⟩

/-- 未被否证的项化简成功。 -/
theorem restrictAt_some_of_not_falsified (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) (notFalsified : ¬ FalsifiedBy restriction term) :
    ∃ restricted, restrictAt restriction term = some restricted := by
  cases simplified : restrictAt restriction term with
  | none =>
      exact absurd ((restrictAt_none_iff_falsifiedBy restriction term).mp simplified) notFalsified
  | some restricted => exact ⟨restricted, rfl⟩

/-- 项在限制下的自由文字及其在项中的原始位置，按出现顺序排列。 -/
def freeWithPositions (restriction : Fin inputCount → Option Bool) :
    Term inputCount → List (Literal inputCount × Nat)
  | [] => []
  | literal :: rest =>
      (if restriction literal.index = none then [(literal, 0)] else []) ++
        (freeWithPositions restriction rest).map (fun entry => (entry.1, entry.2 + 1))

@[simp] theorem freeWithPositions_nil (restriction : Fin inputCount → Option Bool) :
    freeWithPositions restriction (inputCount := inputCount) [] = [] := rfl

theorem freeWithPositions_cons (restriction : Fin inputCount → Option Bool)
    (literal : Literal inputCount) (rest : Term inputCount) :
    freeWithPositions restriction (literal :: rest) =
      (if restriction literal.index = none then [(literal, 0)] else []) ++
        (freeWithPositions restriction rest).map (fun entry => (entry.1, entry.2 + 1)) := rfl

/-- 自由文字表的第一分量正是化简结果。 -/
theorem restrictAt_eq_map_freeWithPositions (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) :
    ∀ {restricted : Term inputCount},
      restrictAt restriction term = some restricted →
      restricted = (freeWithPositions restriction term).map Prod.fst := by
  induction term with
  | nil =>
      intro restricted simplified
      simp only [restrictAt, Option.some.injEq] at simplified
      subst simplified
      rfl
  | cons literal rest inductionHypothesis =>
      intro restricted simplified
      unfold restrictAt at simplified
      cases marked : restriction literal.index with
      | none =>
          rw [marked] at simplified
          dsimp only at simplified
          cases tail : restrictAt restriction rest with
          | none =>
              rw [tail] at simplified
              simp at simplified
          | some tailRestricted =>
              rw [tail] at simplified
              have equality : restricted = literal :: tailRestricted :=
                (Option.some.inj simplified).symm
              rw [equality, inductionHypothesis tail, freeWithPositions_cons, marked]
              simp
      | some value =>
          rw [marked] at simplified
          dsimp only at simplified
          by_cases same : value = literal.value
          · rw [if_pos same] at simplified
            rw [inductionHypothesis simplified, freeWithPositions_cons, marked]
            simp
          · rw [if_neg same] at simplified
            simp at simplified

/-- 自由文字表中的条目对应项中的真实文字与原始位置。 -/
theorem mem_freeWithPositions (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) :
    ∀ {literal : Literal inputCount} {position : Nat},
      (literal, position) ∈ freeWithPositions restriction term →
      term[position]? = some literal ∧ restriction literal.index = none := by
  induction term with
  | nil => intro literal position member; simp [freeWithPositions] at member
  | cons head rest inductionHypothesis =>
      intro literal position member
      rw [freeWithPositions_cons, List.mem_append] at member
      rcases member with first | later
      · split_ifs at first with free
        · rw [List.mem_singleton] at first
          obtain ⟨same, zero⟩ := Prod.mk.inj first
          subst same; subst zero
          exact ⟨rfl, free⟩
        · simp at first
      · rw [List.mem_map] at later
        obtain ⟨entry, entryMember, equality⟩ := later
        obtain ⟨get, free⟩ := inductionHypothesis entryMember
        have literalEquality : literal = entry.1 := (Prod.mk.inj equality).1.symm
        have positionEquality : position = entry.2 + 1 := (Prod.mk.inj equality).2.symm
        subst literalEquality; subst positionEquality
        constructor
        · simpa using get
        · exact free

/-- 自由文字的位置严格小于项长度。 -/
theorem freeWithPositions_position_lt (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) :
    ∀ {literal : Literal inputCount} {position : Nat},
      (literal, position) ∈ freeWithPositions restriction term → position < term.length := by
  intro literal position member
  obtain ⟨get, _⟩ := mem_freeWithPositions restriction term member
  exact (List.getElem?_eq_some_iff.mp get).1

/-- 未被否证的项，其自由文字按序构成化简结果。 -/
theorem restrictAt_eq_some_map_freeWithPositions
    (restriction : Fin inputCount → Option Bool) (term : Term inputCount)
    (notFalsified : ¬ FalsifiedBy restriction term) :
    restrictAt restriction term =
      some ((freeWithPositions restriction term).map Prod.fst) := by
  obtain ⟨restricted, simplified⟩ :=
    restrictAt_some_of_not_falsified restriction term notFalsified
  have equality := restrictAt_eq_map_freeWithPositions restriction term simplified
  rw [simplified, equality]

/-- 项中所有变量互不相同时，自由文字表的变量也互不相同。 -/
theorem freeWithPositions_nodup (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) (nodup : (term.map Literal.index).Nodup) :
    ((freeWithPositions restriction term).map fun entry => entry.1.index).Nodup := by
  induction term with
  | nil => simp [freeWithPositions]
  | cons head rest inductionHypothesis =>
      rw [freeWithPositions_cons, List.map_append]
      have headNotMem : head.index ∉ rest.map Literal.index :=
        (List.nodup_cons.mp nodup).1
      have restNodup : (rest.map Literal.index).Nodup :=
        (List.nodup_cons.mp nodup).2
      have restResult :
          (((freeWithPositions restriction rest).map
            fun entry : Literal inputCount × Nat => (entry.1, entry.2 + 1)).map
            fun entry : Literal inputCount × Nat => entry.1.index).Nodup := by
        rw [List.map_map]
        have functionEquality :
            ((fun entry : Literal inputCount × Nat => entry.1.index) ∘
                fun entry : Literal inputCount × Nat => (entry.1, entry.2 + 1)) =
              (fun entry : Literal inputCount × Nat => entry.1.index) := by
          funext entry
          rfl
        rw [functionEquality]
        exact inductionHypothesis restNodup
      split_ifs with free
      · simp only [List.map_cons, List.map_nil, List.nil_append, List.singleton_append]
        rw [List.nodup_cons]
        constructor
        · intro member
          rw [List.mem_map] at member
          obtain ⟨entry, entryMember, equality⟩ := member
          rw [List.mem_map] at entryMember
          obtain ⟨original, originalMember, originalEquality⟩ := entryMember
          obtain ⟨get, _⟩ := mem_freeWithPositions restriction rest originalMember
          have inRest : original.1 ∈ rest := List.mem_of_getElem? get
          have entryFirst : entry.1 = original.1 := by
            rw [← originalEquality]
          have : head.index ∈ rest.map Literal.index := by
            apply List.mem_map.mpr
            refine ⟨original.1, inRest, ?_⟩
            rw [← equality, entryFirst]
          exact headNotMem this
        · exact restResult
      · simpa using restResult

end Term

namespace Dnf

variable {inputCount : Nat}

/-- 首个未被限制否证的项。 -/
def firstLive (restriction : Fin inputCount → Option Bool) :
    Dnf inputCount → Option (Term inputCount)
  | [] => none
  | term :: rest =>
      if Term.FalsifiedBy restriction term then firstLive restriction rest
      else some term

@[simp] theorem firstLive_nil (restriction : Fin inputCount → Option Bool) :
    firstLive restriction (inputCount := inputCount) [] = none := rfl

theorem firstLive_cons (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) (rest : Dnf inputCount) :
    firstLive restriction (term :: rest) =
      if Term.FalsifiedBy restriction term then firstLive restriction rest
      else some term := rfl

/-- 首个未否证项属于 DNF。 -/
theorem firstLive_mem {restriction : Fin inputCount → Option Bool}
    {dnf : Dnf inputCount} {term : Term inputCount}
    (found : firstLive restriction dnf = some term) : term ∈ dnf := by
  induction dnf with
  | nil => simp [firstLive] at found
  | cons head rest inductionHypothesis =>
      rw [firstLive_cons] at found
      by_cases falsified : Term.FalsifiedBy restriction head
      · rw [if_pos falsified] at found
        exact List.mem_cons_of_mem _ (inductionHypothesis found)
      · rw [if_neg falsified] at found
        simp only [Option.some.injEq] at found
        subst found
        exact List.mem_cons_self ..

/-- 首个未否证项自身未被否证。 -/
theorem firstLive_notFalsified {restriction : Fin inputCount → Option Bool}
    {dnf : Dnf inputCount} {term : Term inputCount}
    (found : firstLive restriction dnf = some term) :
    ¬ Term.FalsifiedBy restriction term := by
  induction dnf with
  | nil => simp [firstLive] at found
  | cons head rest inductionHypothesis =>
      rw [firstLive_cons] at found
      by_cases falsified : Term.FalsifiedBy restriction head
      · rw [if_pos falsified] at found
        exact inductionHypothesis found
      · rw [if_neg falsified] at found
        simp only [Option.some.injEq] at found
        subst found
        exact falsified

/-- 首个未否证项之前的项全部被否证。 -/
theorem firstLive_decomp {restriction : Fin inputCount → Option Bool}
    {dnf : Dnf inputCount} {term : Term inputCount}
    (found : firstLive restriction dnf = some term) :
    ∃ before after, dnf = before ++ term :: after ∧
      ∀ earlier ∈ before, Term.FalsifiedBy restriction earlier := by
  induction dnf with
  | nil => simp [firstLive] at found
  | cons head rest inductionHypothesis =>
      rw [firstLive_cons] at found
      by_cases falsified : Term.FalsifiedBy restriction head
      · rw [if_pos falsified] at found
        obtain ⟨before, after, equality, all⟩ := inductionHypothesis found
        refine ⟨head :: before, after, ?_, ?_⟩
        · simp [equality]
        · intro earlier member
          rcases List.mem_cons.mp member with same | later
          · subst same; exact falsified
          · exact all earlier later
      · rw [if_neg falsified] at found
        simp only [Option.some.injEq] at found
        subst found
        exact ⟨[], rest, rfl, by simp⟩

/-- 没有未否证项等价于所有项都被否证。 -/
theorem firstLive_none_iff (restriction : Fin inputCount → Option Bool)
    (dnf : Dnf inputCount) :
    firstLive restriction dnf = none ↔
      ∀ term ∈ dnf, Term.FalsifiedBy restriction term := by
  induction dnf with
  | nil => simp [firstLive]
  | cons head rest inductionHypothesis =>
      rw [firstLive_cons]
      by_cases falsified : Term.FalsifiedBy restriction head
      · rw [if_pos falsified, inductionHypothesis]
        constructor
        · intro all term member
          rcases List.mem_cons.mp member with same | later
          · subst same; exact falsified
          · exact all term later
        · intro all
          exact fun term member => all term (List.mem_cons_of_mem _ member)
      · rw [if_neg falsified]
        constructor
        · intro impossible; simp at impossible
        · intro all
          exact absurd (all head (List.mem_cons_self ..)) falsified

/-- 被否证的项在化简中消失。 -/
theorem restrictAt_append_of_falsified
    (restriction : Fin inputCount → Option Bool) (before : Dnf inputCount) :
    ∀ {after : Dnf inputCount},
      (∀ earlier ∈ before, Term.FalsifiedBy restriction earlier) →
      Dnf.restrictAt restriction (before ++ after) =
        Dnf.restrictAt restriction after := by
  induction before with
  | nil => intro after all; rfl
  | cons head rest inductionHypothesis =>
      intro after all
      rw [List.cons_append]
      have headKilled : Term.restrictAt restriction head = none :=
        (Term.restrictAt_none_iff_falsifiedBy restriction head).mpr
          (all head (List.mem_cons_self ..))
      have restAll : ∀ earlier ∈ rest, Term.FalsifiedBy restriction earlier :=
        fun earlier member => all earlier (List.mem_cons_of_mem _ member)
      simp [Dnf.restrictAt, headKilled, inductionHypothesis restAll]

/-- 首个未否证项的化简结果就是整个 DNF 化简结果的首项。 -/
theorem restrictAt_eq_cons_of_firstLive
    {restriction : Fin inputCount → Option Bool} {dnf : Dnf inputCount}
    {term : Term inputCount} {literal : Literal inputCount} {lits : Term inputCount}
    (found : firstLive restriction dnf = some term)
    (restricted : Term.restrictAt restriction term = some (literal :: lits)) :
    ∃ rest, Dnf.restrictAt restriction dnf = (literal :: lits) :: rest := by
  obtain ⟨before, after, equality, all⟩ := firstLive_decomp found
  refine ⟨Dnf.restrictAt restriction after, ?_⟩
  calc Dnf.restrictAt restriction dnf
      = Dnf.restrictAt restriction (before ++ term :: after) := by rw [equality]
    _ = Dnf.restrictAt restriction (term :: after) :=
        restrictAt_append_of_falsified restriction before all
    _ = (literal :: lits) :: Dnf.restrictAt restriction after := by
        simp [Dnf.restrictAt, restricted]

/-- DNF 化简不会增加项数。 -/
theorem length_restrictAt_le (restriction : Fin inputCount → Option Bool)
    (dnf : Dnf inputCount) :
    (Dnf.restrictAt restriction dnf).length ≤ dnf.length := by
  induction dnf with
  | nil => rfl
  | cons term rest inductionHypothesis =>
      unfold Dnf.restrictAt
      cases simplified : Term.restrictAt restriction term with
      | none =>
          simp only [List.length_cons]
          exact Nat.le_trans inductionHypothesis (Nat.le_succ _)
      | some restricted =>
          cases restricted with
          | nil =>
              dsimp only
              simp
          | cons literal lits =>
              dsimp only
              simp only [List.length_cons]
              omega

/-- DNF 化简为空当且仅当没有未否证项。 -/
theorem restrictAt_eq_nil_iff (restriction : Fin inputCount → Option Bool)
    (dnf : Dnf inputCount) :
    Dnf.restrictAt restriction dnf = [] ↔ firstLive restriction dnf = none := by
  induction dnf with
  | nil => simp [firstLive]
  | cons head rest inductionHypothesis =>
      rw [firstLive_cons]
      by_cases falsified : Term.FalsifiedBy restriction head
      · have killed : Term.restrictAt restriction head = none :=
          (Term.restrictAt_none_iff_falsifiedBy restriction head).mpr falsified
        rw [if_pos falsified]
        rw [show Dnf.restrictAt restriction (head :: rest) = Dnf.restrictAt restriction rest by
          simp [Dnf.restrictAt, killed]]
        exact inductionHypothesis
      · rw [if_neg falsified]
        obtain ⟨restricted, simplified⟩ :=
          Term.restrictAt_some_of_not_falsified restriction head falsified
        cases restricted with
        | nil => simp [Dnf.restrictAt, simplified]
        | cons literal lits => simp [Dnf.restrictAt, simplified]

end Dnf

end DeltaCircuit.BooleanComplexity
