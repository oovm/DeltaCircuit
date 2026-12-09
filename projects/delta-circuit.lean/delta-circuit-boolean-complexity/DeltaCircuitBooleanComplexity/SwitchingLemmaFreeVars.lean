/-
# Switching Lemma：路径变量都是自由变量

Switching Lemma 的编码器需要知道：规范判定树提取出的长路径，
其变量都自由（未被随机限制固定）。原因有二：

* 限制后的 DNF 只保留自由文字（`Dnf.restrictAt` 的语义）；
* 规范判定树只查询当前 DNF 中的文字（`canonicalTreeAux` 的构造）。

本文件证明：`AllFree ρ G` 在所有 `restrictAt` 下保持，
并沿规范判定树与 `findPath` 传播到路径变量。
-/
import DeltaCircuitBooleanComplexity.SwitchingLemmaSetup

namespace DeltaCircuit.BooleanComplexity

/-- 部分赋值语义与 `extend` 一致。 -/
theorem RandomRestriction.asFunction_eq_none {inputCount : Nat}
    (restriction : RandomRestriction inputCount) (index : Fin inputCount) :
    restriction.asFunction index = none ↔ index ∈ restriction.free := by
  unfold RandomRestriction.asFunction
  by_cases member : index ∈ restriction.free <;> simp [member]

/-- DNF 的所有文字都引用限制的自由变量。 -/
def Dnf.AllFree {inputCount : Nat} (restriction : RandomRestriction inputCount)
    (dnf : Dnf inputCount) : Prop :=
  ∀ term ∈ dnf, ∀ literal ∈ term, literal.index ∈ restriction.free

namespace Term

variable {inputCount : Nat}

/-- 限制后的项只含原项的文字。 -/
theorem restrictAt_literals_subset (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) :
    ∀ {restricted : Term inputCount},
      restrictAt restriction term = some restricted →
      ∀ literal ∈ restricted, literal ∈ term := by
  induction term with
  | nil =>
      intro restricted simplified literal member
      simp only [restrictAt, Option.some.injEq] at simplified
      subst simplified
      simp at member
  | cons head tail inductionHypothesis =>
      intro restricted simplified literal member
      unfold restrictAt at simplified
      cases marked : restriction head.index with
      | none =>
          rw [marked] at simplified
          dsimp only at simplified
          cases tailSimplified : restrictAt restriction tail with
          | none =>
              rw [tailSimplified] at simplified
              simp at simplified
          | some tail' =>
              rw [tailSimplified] at simplified
              have restrictedEquality : restricted = head :: tail' :=
                (Option.some.inj simplified).symm
              rw [restrictedEquality] at member
              rcases List.mem_cons.mp member with same | later
              · subst same
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (inductionHypothesis tailSimplified literal later)
      | some value =>
          rw [marked] at simplified
          dsimp only at simplified
          by_cases same : value = head.value
          · rw [if_pos same] at simplified
            exact List.mem_cons_of_mem _ (inductionHypothesis simplified literal member)
          · rw [if_neg same] at simplified
            simp at simplified

/-- 限制成功保留下来的文字在限制下是自由的。 -/
theorem restrictAt_literals_none (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) :
    ∀ {restricted : Term inputCount},
      restrictAt restriction term = some restricted →
      ∀ literal ∈ restricted, restriction literal.index = none := by
  induction term with
  | nil =>
      intro restricted simplified literal member
      simp only [restrictAt, Option.some.injEq] at simplified
      subst simplified
      simp at member
  | cons head tail inductionHypothesis =>
      intro restricted simplified literal member
      unfold restrictAt at simplified
      cases marked : restriction head.index with
      | none =>
          rw [marked] at simplified
          dsimp only at simplified
          cases tailSimplified : restrictAt restriction tail with
          | none =>
              rw [tailSimplified] at simplified
              simp at simplified
          | some tail' =>
              rw [tailSimplified] at simplified
              have restrictedEquality : restricted = head :: tail' :=
                (Option.some.inj simplified).symm
              rw [restrictedEquality] at member
              rcases List.mem_cons.mp member with same | later
              · subst same
                exact marked
              · exact inductionHypothesis tailSimplified literal later
      | some value =>
          rw [marked] at simplified
          dsimp only at simplified
          by_cases same : value = head.value
          · rw [if_pos same] at simplified
            exact inductionHypothesis simplified literal member
          · rw [if_neg same] at simplified
            simp at simplified

end Term

namespace Dnf

variable {inputCount : Nat}

/-- 限制后的 DNF 中每个文字都来自原 DNF。 -/
theorem restrictAt_literals_mem (restriction : Fin inputCount → Option Bool)
    (dnf : Dnf inputCount) :
    ∀ term ∈ restrictAt restriction dnf,
      term = [] ∨ ∃ original ∈ dnf, ∀ literal ∈ term, literal ∈ original := by
  induction dnf with
  | nil =>
      intro term member
      simp at member
  | cons head rest inductionHypothesis =>
      intro term member
      cases simplified : Term.restrictAt restriction head with
      | none =>
          have member' : term ∈ Dnf.restrictAt restriction rest := by
            simpa [Dnf.restrictAt, simplified] using member
          rcases inductionHypothesis term member' with empty | ⟨original, originalMember, contained⟩
          · exact Or.inl empty
          · exact Or.inr ⟨original, List.mem_cons_of_mem _ originalMember, contained⟩
      | some restricted =>
          cases restricted with
          | nil =>
              have memberEq : term = [] := by
                simpa [Dnf.restrictAt, simplified] using member
              exact Or.inl memberEq
          | cons literal lits =>
              have member' : term = literal :: lits ∨
                  term ∈ Dnf.restrictAt restriction rest := by
                simpa [Dnf.restrictAt, simplified] using member
              rcases member' with same | later
              · subst same
                refine Or.inr ⟨head, List.mem_cons_self .., ?_⟩
                intro lit inLit
                exact Term.restrictAt_literals_subset restriction head simplified lit inLit
              · rcases inductionHypothesis term later with empty | ⟨original, originalMember, contained⟩
                · exact Or.inl empty
                · exact Or.inr ⟨original, List.mem_cons_of_mem _ originalMember, contained⟩

/-- 限制后的 DNF 中保留下来的文字在限制下是自由的。 -/
theorem restrictAt_literals_none (restriction : Fin inputCount → Option Bool)
    (dnf : Dnf inputCount) :
    ∀ term ∈ restrictAt restriction dnf,
      ∀ literal ∈ term, restriction literal.index = none := by
  induction dnf with
  | nil =>
      intro term member
      simp at member
  | cons head rest inductionHypothesis =>
      intro term member
      cases simplified : Term.restrictAt restriction head with
      | none =>
          have member' : term ∈ Dnf.restrictAt restriction rest := by
            simpa [Dnf.restrictAt, simplified] using member
          exact inductionHypothesis term member'
      | some restricted =>
          cases restricted with
          | nil =>
              have memberEq : term = [] := by
                simpa [Dnf.restrictAt, simplified] using member
              subst memberEq
              intro literal inLiteral
              simp at inLiteral
          | cons literal lits =>
              have member' : term = literal :: lits ∨
                  term ∈ Dnf.restrictAt restriction rest := by
                simpa [Dnf.restrictAt, simplified] using member
              rcases member' with same | later
              · subst same
                intro lit inLit
                exact Term.restrictAt_literals_none restriction head simplified lit inLit
              · exact inductionHypothesis term later

/-- `AllFree` 在任何限制下保持。 -/
theorem allFree_restrictAt (restriction : Fin inputCount → Option Bool)
    (allFreeRestriction : RandomRestriction inputCount) (dnf : Dnf inputCount)
    (free : Dnf.AllFree allFreeRestriction dnf) :
    Dnf.AllFree allFreeRestriction (Dnf.restrictAt restriction dnf) := by
  intro term member literal inLiteral
  have classification := restrictAt_literals_mem restriction dnf term member
  rcases classification with empty | ⟨original, originalMember, contained⟩
  · subst empty
    simp at inLiteral
  · exact free original originalMember literal (contained literal inLiteral)

/-- 限制后的 DNF 只含自由变量。 -/
theorem restrict_allFree (restriction : RandomRestriction inputCount)
    (dnf : Dnf inputCount) :
    Dnf.AllFree restriction (Dnf.restrict restriction dnf) := by
  intro term member literal inLiteral
  have kept :=
    restrictAt_literals_none restriction.asFunction dnf term member literal inLiteral
  exact (RandomRestriction.asFunction_eq_none restriction literal.index).mp kept

end Dnf

namespace DecisionTree

variable {inputCount : Nat}

/-- 规范判定树在 `fuel + 1` 与非空首项上的展开。 -/
theorem canonicalTreeAux_succ_cons (fuel : Nat) (literal : Literal inputCount)
    (lits : Term inputCount) (rest : Dnf inputCount) :
    (Dnf.canonicalTreeAux (fuel + 1) ((literal :: lits) :: rest)) =
      .node literal.index
        (Dnf.canonicalTreeAux fuel
          (Dnf.restrictAt (Restriction.singleton literal.index false)
            ((literal :: lits) :: rest)))
        (Dnf.canonicalTreeAux fuel
          (Dnf.restrictAt (Restriction.singleton literal.index true)
            ((literal :: lits) :: rest))) := rfl

/-- 若 DNF 只含自由文字，规范树提取的路径变量都自由。 -/
theorem findPath_vars_free (restriction : RandomRestriction inputCount) :
    ∀ (depth treeFuel : Nat) (dnf : Dnf inputCount),
      Dnf.AllFree restriction dnf →
      ∀ {path : List (Fin inputCount × Bool)},
        findPath depth (Dnf.canonicalTreeAux treeFuel dnf) = some path →
        ∀ entry ∈ path, entry.1 ∈ restriction.free := by
  intro depth
  induction depth with
  | zero =>
      intro treeFuel dnf free path found entry member
      simp only [findPath, Option.some.injEq] at found
      subst found
      simp at member
  | succ depth inductionHypothesis =>
      intro treeFuel dnf free path found entry member
      cases treeFuel with
      | zero => simp [Dnf.canonicalTreeAux, findPath] at found
      | succ treeFuel =>
          cases dnf with
          | nil => simp [Dnf.canonicalTreeAux, findPath] at found
          | cons term rest =>
              cases term with
              | nil => simp [Dnf.canonicalTreeAux, findPath] at found
              | cons literal lits =>
                  rw [canonicalTreeAux_succ_cons] at found
                  unfold findPath at found
                  have literalFree : literal.index ∈ restriction.free :=
                    free (literal :: lits) (List.mem_cons_self ..) literal
                      (List.mem_cons_self ..)
                  have zeroFree : Dnf.AllFree restriction
                      (Dnf.restrictAt (Restriction.singleton literal.index false)
                        ((literal :: lits) :: rest)) :=
                    Dnf.allFree_restrictAt _ restriction _ free
                  have oneFree : Dnf.AllFree restriction
                      (Dnf.restrictAt (Restriction.singleton literal.index true)
                        ((literal :: lits) :: rest)) :=
                    Dnf.allFree_restrictAt _ restriction _ free
                  cases zeroFound : findPath depth
                      (Dnf.canonicalTreeAux treeFuel
                        (Dnf.restrictAt (Restriction.singleton literal.index false)
                          ((literal :: lits) :: rest))) with
                  | some zeroPath =>
                      rw [zeroFound] at found
                      simp only [Option.some.injEq] at found
                      subst found
                      rw [List.mem_cons] at member
                      rcases member with same | later
                      · subst same
                        exact literalFree
                      · exact inductionHypothesis treeFuel _ zeroFree zeroFound entry later
                  | none =>
                      rw [zeroFound] at found
                      cases oneFound : findPath depth
                          (Dnf.canonicalTreeAux treeFuel
                            (Dnf.restrictAt (Restriction.singleton literal.index true)
                              ((literal :: lits) :: rest))) with
                      | some onePath =>
                          rw [oneFound] at found
                          simp only [Option.some.injEq] at found
                          subst found
                          rw [List.mem_cons] at member
                          rcases member with same | later
                          · subst same
                            exact literalFree
                          · exact inductionHypothesis treeFuel _ oneFree oneFound entry later
                      | none => simp [oneFound] at found

/-- 坏限制的路径变量都在自由集中。 -/
theorem path_variables_free (restriction : RandomRestriction inputCount)
    (dnf : Dnf inputCount) (depth : Nat) {path : List (Fin inputCount × Bool)}
    (found : findPath depth (Dnf.canonicalTree (Dnf.restrict restriction dnf)) = some path) :
    ∀ entry ∈ path, entry.1 ∈ restriction.free :=
  findPath_vars_free restriction depth ((Dnf.restrict restriction dnf).totalLiterals + 1)
    (Dnf.restrict restriction dnf) (Dnf.restrict_allFree restriction dnf) found

end DecisionTree

namespace Term

variable {inputCount : Nat}

/-- 单变量限制后的项不再含有被限制的变量。 -/
theorem restrictAt_singleton_no (index : Fin inputCount) (value : Bool)
    (term : Term inputCount) :
    ∀ {restricted : Term inputCount},
      Term.restrictAt (Restriction.singleton index value) term = some restricted →
      ∀ literal ∈ restricted, literal.index ≠ index := by
  induction term with
  | nil =>
      intro restricted simplified literal member
      simp only [Term.restrictAt, Option.some.injEq] at simplified
      subst simplified
      simp at member
  | cons head tail inductionHypothesis =>
      intro restricted simplified literal member
      unfold Term.restrictAt at simplified
      by_cases same : head.index = index
      · subst same
        rw [Restriction.singleton_same] at simplified
        dsimp only at simplified
        by_cases matching : value = head.value
        · rw [if_pos matching] at simplified
          exact inductionHypothesis simplified literal member
        · rw [if_neg matching] at simplified
          simp at simplified
      · have marked : Restriction.singleton index value head.index = none :=
          Restriction.singleton_other index head.index value same
        rw [marked] at simplified
        dsimp only at simplified
        cases tailSimplified : Term.restrictAt (Restriction.singleton index value) tail with
        | none =>
            rw [tailSimplified] at simplified
            simp at simplified
        | some tail' =>
            rw [tailSimplified] at simplified
            have restrictedEquality : restricted = head :: tail' :=
              (Option.some.inj simplified).symm
            rw [restrictedEquality] at member
            rcases List.mem_cons.mp member with headSame | later
            · subst headSame
              exact same
            · exact inductionHypothesis tailSimplified literal later

end Term

namespace Dnf

variable {inputCount : Nat}

/-- 单变量限制后的 DNF 不再含有被限制的变量。 -/
theorem restrictAt_singleton_no (index : Fin inputCount) (value : Bool)
    (dnf : Dnf inputCount) :
    ∀ term ∈ Dnf.restrictAt (Restriction.singleton index value) dnf,
      ∀ literal ∈ term, literal.index ≠ index := by
  induction dnf with
  | nil =>
      intro term member
      simp at member
  | cons head rest inductionHypothesis =>
      intro term member
      cases simplified : Term.restrictAt (Restriction.singleton index value) head with
      | none =>
          have member' : term ∈ Dnf.restrictAt (Restriction.singleton index value) rest := by
            simpa [Dnf.restrictAt, simplified] using member
          exact inductionHypothesis term member'
      | some restricted =>
          cases restricted with
          | nil =>
              have memberEq : term = [] := by
                simpa [Dnf.restrictAt, simplified] using member
              subst memberEq
              intro literal inLiteral
              simp at inLiteral
          | cons literal lits =>
              have member' : term = literal :: lits ∨
                  term ∈ Dnf.restrictAt (Restriction.singleton index value) rest := by
                simpa [Dnf.restrictAt, simplified] using member
              rcases member' with same | later
              · subst same
                intro lit inLit
                exact Term.restrictAt_singleton_no index value head simplified lit inLit
              · exact inductionHypothesis term later

/-- 不含某变量的性质在任何限制下保持。 -/
theorem avoid_restrictAt (restriction : Fin inputCount → Option Bool)
    (target : Fin inputCount) (dnf : Dnf inputCount)
    (avoid : ∀ term ∈ dnf, ∀ literal ∈ term, literal.index ≠ target) :
    ∀ term ∈ Dnf.restrictAt restriction dnf, ∀ literal ∈ term, literal.index ≠ target := by
  intro term member literal inLiteral
  have classification := Dnf.restrictAt_literals_mem restriction dnf term member
  rcases classification with empty | ⟨original, originalMember, contained⟩
  · subst empty
    simp at inLiteral
  · exact avoid original originalMember literal (contained literal inLiteral)

end Dnf

namespace DecisionTree

variable {inputCount : Nat}

/-- 规范树提取的路径自动避开被限制的变量。 -/
theorem findPath_vars_avoid (restriction : RandomRestriction inputCount) (target : Fin inputCount) :
    ∀ (depth treeFuel : Nat) (dnf : Dnf inputCount),
      (∀ term ∈ dnf, ∀ literal ∈ term, literal.index ≠ target) →
      ∀ {path : List (Fin inputCount × Bool)},
        findPath depth (Dnf.canonicalTreeAux treeFuel dnf) = some path →
        ∀ entry ∈ path, entry.1 ≠ target := by
  intro depth
  induction depth with
  | zero =>
      intro treeFuel dnf avoid path found entry member
      simp only [findPath, Option.some.injEq] at found
      subst found
      simp at member
  | succ depth inductionHypothesis =>
      intro treeFuel dnf avoid path found entry member
      cases treeFuel with
      | zero => simp [Dnf.canonicalTreeAux, findPath] at found
      | succ treeFuel =>
          cases dnf with
          | nil => simp [Dnf.canonicalTreeAux, findPath] at found
          | cons term rest =>
              cases term with
              | nil => simp [Dnf.canonicalTreeAux, findPath] at found
              | cons literal lits =>
                  rw [canonicalTreeAux_succ_cons] at found
                  unfold findPath at found
                  have literalAvoid : literal.index ≠ target :=
                    avoid (literal :: lits) (List.mem_cons_self ..) literal
                      (List.mem_cons_self ..)
                  have zeroAvoid : ∀ term ∈ Dnf.restrictAt
                      (Restriction.singleton literal.index false)
                      ((literal :: lits) :: rest), ∀ lit ∈ term, lit.index ≠ target :=
                    Dnf.avoid_restrictAt _ target _ avoid
                  have oneAvoid : ∀ term ∈ Dnf.restrictAt
                      (Restriction.singleton literal.index true)
                      ((literal :: lits) :: rest), ∀ lit ∈ term, lit.index ≠ target :=
                    Dnf.avoid_restrictAt _ target _ avoid
                  cases zeroFound : findPath depth
                      (Dnf.canonicalTreeAux treeFuel
                        (Dnf.restrictAt (Restriction.singleton literal.index false)
                          ((literal :: lits) :: rest))) with
                  | some zeroPath =>
                      rw [zeroFound] at found
                      simp only [Option.some.injEq] at found
                      subst found
                      rw [List.mem_cons] at member
                      rcases member with same | later
                      · subst same
                        exact literalAvoid
                      · exact inductionHypothesis treeFuel _ zeroAvoid zeroFound entry later
                  | none =>
                      rw [zeroFound] at found
                      cases oneFound : findPath depth
                          (Dnf.canonicalTreeAux treeFuel
                            (Dnf.restrictAt (Restriction.singleton literal.index true)
                              ((literal :: lits) :: rest))) with
                      | some onePath =>
                          rw [oneFound] at found
                          simp only [Option.some.injEq] at found
                          subst found
                          rw [List.mem_cons] at member
                          rcases member with same | later
                          · subst same
                            exact literalAvoid
                          · exact inductionHypothesis treeFuel _ oneAvoid oneFound entry later
                      | none => simp [oneFound] at found

/-- 规范树提取的路径变量两两不同。 -/
theorem findPath_vars_nodup (restriction : RandomRestriction inputCount) :
    ∀ (depth treeFuel : Nat) (dnf : Dnf inputCount),
      ∀ {path : List (Fin inputCount × Bool)},
        findPath depth (Dnf.canonicalTreeAux treeFuel dnf) = some path →
        (path.map Prod.fst).Nodup := by
  intro depth
  induction depth with
  | zero =>
      intro treeFuel dnf path found
      simp only [findPath, Option.some.injEq] at found
      subst found
      simp
  | succ depth inductionHypothesis =>
      intro treeFuel dnf path found
      cases treeFuel with
      | zero => simp [Dnf.canonicalTreeAux, findPath] at found
      | succ treeFuel =>
          cases dnf with
          | nil => simp [Dnf.canonicalTreeAux, findPath] at found
          | cons term rest =>
              cases term with
              | nil => simp [Dnf.canonicalTreeAux, findPath] at found
              | cons literal lits =>
                  rw [canonicalTreeAux_succ_cons] at found
                  unfold findPath at found
                  have zeroNo : ∀ term ∈ Dnf.restrictAt
                      (Restriction.singleton literal.index false)
                      ((literal :: lits) :: rest), ∀ lit ∈ term, lit.index ≠ literal.index :=
                    Dnf.restrictAt_singleton_no literal.index false _
                  have oneNo : ∀ term ∈ Dnf.restrictAt
                      (Restriction.singleton literal.index true)
                      ((literal :: lits) :: rest), ∀ lit ∈ term, lit.index ≠ literal.index :=
                    Dnf.restrictAt_singleton_no literal.index true _
                  cases zeroFound : findPath depth
                      (Dnf.canonicalTreeAux treeFuel
                        (Dnf.restrictAt (Restriction.singleton literal.index false)
                          ((literal :: lits) :: rest))) with
                  | some zeroPath =>
                      rw [zeroFound] at found
                      simp only [Option.some.injEq] at found
                      subst found
                      rw [List.map_cons, List.nodup_cons]
                      refine ⟨?_, inductionHypothesis treeFuel _ zeroFound⟩
                      intro inVars
                      obtain ⟨entry, entryMember, entryValue⟩ := List.mem_map.mp inVars
                      have avoid := findPath_vars_avoid restriction literal.index depth treeFuel
                        _ zeroNo zeroFound entry entryMember
                      exact avoid entryValue
                  | none =>
                      rw [zeroFound] at found
                      cases oneFound : findPath depth
                          (Dnf.canonicalTreeAux treeFuel
                            (Dnf.restrictAt (Restriction.singleton literal.index true)
                              ((literal :: lits) :: rest))) with
                      | some onePath =>
                          rw [oneFound] at found
                          simp only [Option.some.injEq] at found
                          subst found
                          rw [List.map_cons, List.nodup_cons]
                          refine ⟨?_, inductionHypothesis treeFuel _ oneFound⟩
                          intro inVars
                          obtain ⟨entry, entryMember, entryValue⟩ := List.mem_map.mp inVars
                          have avoid := findPath_vars_avoid restriction literal.index depth treeFuel
                            _ oneNo oneFound entry entryMember
                          exact avoid entryValue
                      | none => simp [oneFound] at found

/-- 坏限制的长路径变量两两不同。 -/
theorem path_variables_nodup (restriction : RandomRestriction inputCount)
    (dnf : Dnf inputCount) (depth : Nat) {path : List (Fin inputCount × Bool)}
    (found : findPath depth (Dnf.canonicalTree (Dnf.restrict restriction dnf)) = some path) :
    (path.map Prod.fst).Nodup :=
  findPath_vars_nodup restriction depth _ (Dnf.restrict restriction dnf) found

end DecisionTree

end DeltaCircuit.BooleanComplexity
