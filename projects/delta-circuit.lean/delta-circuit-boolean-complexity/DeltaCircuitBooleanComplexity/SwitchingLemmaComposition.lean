/-
# Switching Lemma：限制的复合

连续施加两个部分赋值，等价于施加它们的合并（在定义域不冲突时）。
编码器沿路径逐段限制后续 DNF，需要用这条复合律把
“先按随机限制、再按路径限制”改写为“按累计限制”。
-/
import DeltaCircuitBooleanComplexity.SwitchingLemmaFullTreeChunks

namespace DeltaCircuit.BooleanComplexity

/-- 两个部分赋值的合并：`second` 优先。 -/
def Restriction.combine {inputCount : Nat}
    (first second : Fin inputCount → Option Bool) : Fin inputCount → Option Bool :=
  fun index =>
    match second index with
    | some value => some value
    | none => first index

/-- 合并与单点更新交换。 -/
theorem combine_update {inputCount : Nat} (first second : Fin inputCount → Option Bool)
    (index : Fin inputCount) (value : Bool) :
    Restriction.combine first (Function.update second index (some value)) =
      Function.update (Restriction.combine first second) index (some value) := by
  funext other
  by_cases same : other = index
  · subst same
    simp [Restriction.combine]
  · simp only [Restriction.combine, Function.update_of_ne same]

/-- 逐段更新与合并交换。 -/
theorem combine_updateAll {inputCount : Nat} (first : Fin inputCount → Option Bool)
    (second : Fin inputCount → Option Bool) (chunk : List (Fin inputCount × Bool)) :
    Restriction.combine first (DecisionTree.updateAll second chunk) =
      DecisionTree.updateAll (Restriction.combine first second) chunk := by
  induction chunk generalizing second with
  | nil => rfl
  | cons entry rest inductionHypothesis =>
      rw [DecisionTree.updateAll_cons, DecisionTree.updateAll_cons,
        inductionHypothesis (Function.update second entry.1 (some entry.2)),
        combine_update first second entry.1 entry.2]

namespace Term

variable {inputCount : Nat}

/-- 首文字自由时的化简展开。 -/
theorem restrictAt_cons_none (restriction : Fin inputCount → Option Bool)
    (head : Literal inputCount) (tail : Term inputCount)
    (marked : restriction head.index = none) :
    restrictAt restriction (head :: tail) =
      (restrictAt restriction tail).map (head :: ·) := by
  simp [restrictAt, marked]

/-- 首文字被固定时的化简展开。 -/
theorem restrictAt_cons_some (restriction : Fin inputCount → Option Bool)
    (head : Literal inputCount) (tail : Term inputCount) (value : Bool)
    (marked : restriction head.index = some value) :
    restrictAt restriction (head :: tail) =
      if value = head.value then restrictAt restriction tail else none := by
  simp [restrictAt, marked]

/-- 项的限制复合律（定义域不冲突时）。 -/
theorem restrictAt_restrictAt (first second : Fin inputCount → Option Bool)
    (disjoint : ∀ index value, second index = some value → first index = none)
    (term : Term inputCount) :
    (restrictAt first term).bind (restrictAt second) =
      restrictAt (Restriction.combine first second) term := by
  induction term with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      cases firstMarked : first head.index with
      | none =>
          cases secondMarked : second head.index with
          | none =>
              have combinedMarked :
                  Restriction.combine first second head.index = none := by
                simp [Restriction.combine, secondMarked, firstMarked]
              rw [restrictAt_cons_none first head tail firstMarked,
                restrictAt_cons_none (Restriction.combine first second) head tail combinedMarked]
              cases tailFirst : restrictAt first tail with
              | none =>
                  have reduced : Term.restrictAt (Restriction.combine first second) tail = none := by
                    have := inductionHypothesis
                    rw [tailFirst] at this
                    simpa using this.symm
                  rw [Option.map_none, reduced, Option.map_none]
                  rfl
              | some restricted =>
                  have reduced :
                      Term.restrictAt (Restriction.combine first second) tail =
                        Term.restrictAt second restricted := by
                    have := inductionHypothesis
                    rw [tailFirst] at this
                    simpa using this.symm
                  rw [Option.map_some, reduced]
                  show Term.restrictAt second (head :: restricted) =
                    Option.map (fun x => head :: x) (Term.restrictAt second restricted)
                  rw [restrictAt_cons_none second head restricted secondMarked]
          | some value =>
              have combinedMarked :
                  Restriction.combine first second head.index = some value := by
                simp [Restriction.combine, secondMarked]
              rw [restrictAt_cons_none first head tail firstMarked,
                restrictAt_cons_some (Restriction.combine first second) head tail value
                  combinedMarked]
              cases tailFirst : restrictAt first tail with
              | none =>
                  have reduced : Term.restrictAt (Restriction.combine first second) tail = none := by
                    have := inductionHypothesis
                    rw [tailFirst] at this
                    simpa using this.symm
                  rw [Option.map_none, reduced]
                  by_cases same : value = head.value <;> simp [same]
              | some restricted =>
                  have reduced :
                      Term.restrictAt (Restriction.combine first second) tail =
                        Term.restrictAt second restricted := by
                    have := inductionHypothesis
                    rw [tailFirst] at this
                    simpa using this.symm
                  rw [Option.map_some, reduced]
                  show Term.restrictAt second (head :: restricted) =
                    (if value = head.value then Term.restrictAt second restricted else none)
                  rw [restrictAt_cons_some second head restricted value secondMarked]
      | some fixedValue =>
          have secondMarked : second head.index = none := by
            cases marked : second head.index with
            | none => rfl
            | some value =>
                exact absurd (disjoint head.index value marked) (by simp [firstMarked])
          have combinedMarked :
              Restriction.combine first second head.index = some fixedValue := by
            simp [Restriction.combine, secondMarked, firstMarked]
          rw [restrictAt_cons_some first head tail fixedValue firstMarked,
            restrictAt_cons_some (Restriction.combine first second) head tail fixedValue
              combinedMarked]
          by_cases same : fixedValue = head.value
          · simp [same, inductionHypothesis]
          · simp [same]

end Term

namespace Dnf

variable {inputCount : Nat}

/-- 首项被否证时的化简展开。 -/
theorem restrictAt_cons_none (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) (rest : Dnf inputCount)
    (simplified : Term.restrictAt restriction term = none) :
    Dnf.restrictAt restriction (term :: rest) = Dnf.restrictAt restriction rest := by
  simp [Dnf.restrictAt, simplified]

/-- 首项被满足时的化简展开。 -/
theorem restrictAt_cons_nil (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) (rest : Dnf inputCount)
    (simplified : Term.restrictAt restriction term = some []) :
    Dnf.restrictAt restriction (term :: rest) = [[]] := by
  simp [Dnf.restrictAt, simplified]

/-- 首项化简为非空项时的展开。 -/
theorem restrictAt_cons_cons (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) (rest : Dnf inputCount)
    (literal : Literal inputCount) (lits : Term inputCount)
    (simplified : Term.restrictAt restriction term = some (literal :: lits)) :
    Dnf.restrictAt restriction (term :: rest) =
      (literal :: lits) :: Dnf.restrictAt restriction rest := by
  simp [Dnf.restrictAt, simplified]

/-- DNF 的限制复合律（定义域不冲突时）。 -/
theorem restrictAt_restrictAt (first second : Fin inputCount → Option Bool)
    (disjoint : ∀ index value, second index = some value → first index = none)
    (dnf : Dnf inputCount) :
    Dnf.restrictAt second (Dnf.restrictAt first dnf) =
      Dnf.restrictAt (Restriction.combine first second) dnf := by
  induction dnf with
  | nil => rfl
  | cons term rest inductionHypothesis =>
      cases firstTerm : Term.restrictAt first term with
      | none =>
          have combinedNone : Term.restrictAt (Restriction.combine first second) term = none := by
            have bind := Term.restrictAt_restrictAt first second disjoint term
            rw [firstTerm] at bind
            simpa using bind.symm
          rw [Dnf.restrictAt_cons_none first term rest firstTerm,
            Dnf.restrictAt_cons_none (Restriction.combine first second) term rest combinedNone]
          exact inductionHypothesis
      | some restricted =>
          cases restricted with
          | nil =>
              have combinedNil :
                  Term.restrictAt (Restriction.combine first second) term = some [] := by
                have bind := Term.restrictAt_restrictAt first second disjoint term
                rw [firstTerm] at bind
                have reduced : (some [] : Option (Term inputCount)).bind
                    (Term.restrictAt second) = some [] := rfl
                rw [reduced] at bind
                exact bind.symm
              rw [Dnf.restrictAt_cons_nil first term rest firstTerm,
                Dnf.restrictAt_cons_nil (Restriction.combine first second) term rest combinedNil]
              rfl
          | cons literal lits =>
              cases secondTerm : Term.restrictAt second (literal :: lits) with
              | none =>
                  have combinedNone :
                      Term.restrictAt (Restriction.combine first second) term = none := by
                    have bind := Term.restrictAt_restrictAt first second disjoint term
                    have secondEq :
                        (Term.restrictAt first term).bind (Term.restrictAt second) = none := by
                      rw [firstTerm]
                      exact secondTerm
                    rw [secondEq] at bind
                    exact bind.symm
                  rw [Dnf.restrictAt_cons_cons first term rest literal lits firstTerm,
                    Dnf.restrictAt_cons_none (Restriction.combine first second) term rest combinedNone,
                    Dnf.restrictAt_cons_none second (literal :: lits)
                      (Dnf.restrictAt first rest) secondTerm]
                  exact inductionHypothesis
              | some doubleRestricted =>
                  cases doubleRestricted with
                  | nil =>
                      have combinedNil :
                          Term.restrictAt (Restriction.combine first second) term = some [] := by
                        have bind := Term.restrictAt_restrictAt first second disjoint term
                        have secondEq :
                            (Term.restrictAt first term).bind (Term.restrictAt second) = some [] := by
                          rw [firstTerm]
                          exact secondTerm
                        rw [secondEq] at bind
                        exact bind.symm
                      rw [Dnf.restrictAt_cons_cons first term rest literal lits firstTerm,
                        Dnf.restrictAt_cons_nil (Restriction.combine first second) term rest
                          combinedNil,
                        Dnf.restrictAt_cons_nil second (literal :: lits)
                          (Dnf.restrictAt first rest) secondTerm]
                  | cons final lits' =>
                      have combinedFinal :
                          Term.restrictAt (Restriction.combine first second) term =
                            some (final :: lits') := by
                        have bind := Term.restrictAt_restrictAt first second disjoint term
                        have secondEq :
                            (Term.restrictAt first term).bind (Term.restrictAt second) =
                              some (final :: lits') := by
                          rw [firstTerm]
                          exact secondTerm
                        rw [secondEq] at bind
                        exact bind.symm
                      rw [Dnf.restrictAt_cons_cons first term rest literal lits firstTerm,
                        Dnf.restrictAt_cons_cons (Restriction.combine first second) term rest
                          final lits' combinedFinal,
                        Dnf.restrictAt_cons_cons second (literal :: lits)
                          (Dnf.restrictAt first rest) final lits' secondTerm]
                      rw [inductionHypothesis]

end Dnf

end DeltaCircuit.BooleanComplexity
