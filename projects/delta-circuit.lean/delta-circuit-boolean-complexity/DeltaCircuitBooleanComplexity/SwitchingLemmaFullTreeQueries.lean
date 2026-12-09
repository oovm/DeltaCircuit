/-
# Switching Lemma：全查询树的查询变量

本文件分析全查询树查询了哪些变量：

* `DecisionTree.Queries`：树中出现的查询变量；
* 链与接树的查询变量都在原 DNF 的文字变量中；
* 若 DNF 的所有文字在某限制下自由，则全查询树只查询该限制下的自由变量。
-/
import DeltaCircuitBooleanComplexity.SwitchingLemmaFullTree

namespace DeltaCircuit.BooleanComplexity

namespace DecisionTree

variable {inputCount : Nat}

/-- 树中查询过的变量。 -/
def Queries (tree : DecisionTree inputCount) (index : Fin inputCount) : Prop :=
  match tree with
  | .leaf _ => False
  | .node position zero one => position = index ∨ zero.Queries index ∨ one.Queries index

@[simp] theorem queries_leaf (value : Bool) (index : Fin inputCount) :
    ¬ (DecisionTree.leaf value : DecisionTree inputCount).Queries index := by
  simp [Queries]

@[simp] theorem queries_node (position : Fin inputCount)
    (zero one : DecisionTree inputCount) (index : Fin inputCount) :
    (DecisionTree.node position zero one).Queries index ↔
      position = index ∨ zero.Queries index ∨ one.Queries index := Iff.rfl

/-- 死链查询的正是项中文字的变量。 -/
theorem deadChain_queries (term : Term inputCount) :
    ∀ index, (deadChain term).Queries index ↔
      ∃ literal ∈ term, literal.index = index := by
  induction term with
  | nil =>
      intro index
      constructor
      · intro query
        exact absurd query (by simp [deadChain])
      · rintro ⟨literal, member, _⟩
        simp at member
  | cons head rest inductionHypothesis =>
      intro index
      simp only [deadChain, queries_node]
      constructor
      · rintro (same | restQuery | restQuery)
        · exact ⟨head, List.mem_cons_self .., same⟩
        · obtain ⟨literal, member, equality⟩ := (inductionHypothesis index).mp restQuery
          exact ⟨literal, List.mem_cons_of_mem _ member, equality⟩
        · obtain ⟨literal, member, equality⟩ := (inductionHypothesis index).mp restQuery
          exact ⟨literal, List.mem_cons_of_mem _ member, equality⟩
      · rintro ⟨literal, member, equality⟩
        rcases List.mem_cons.mp member with same | later
        · subst same
          exact Or.inl equality
        · exact Or.inr (Or.inl ((inductionHypothesis index).mpr ⟨literal, later, equality⟩))

/-- 活链查询的正是项中文字的变量。 -/
theorem liveChain_queries (term : Term inputCount) :
    ∀ index, (liveChain term).Queries index ↔
      ∃ literal ∈ term, literal.index = index := by
  induction term with
  | nil =>
      intro index
      constructor
      · intro query
        exact absurd query (by simp [liveChain])
      · rintro ⟨literal, member, _⟩
        simp at member
  | cons head rest inductionHypothesis =>
      intro index
      rw [liveChain]
      by_cases headValue : head.value
      · rw [if_pos headValue]
        simp only [queries_node]
        constructor
        · rintro (same | deadQuery | liveQuery)
          · exact ⟨head, List.mem_cons_self .., same⟩
          · obtain ⟨literal, member, equality⟩ := (deadChain_queries rest index).mp deadQuery
            exact ⟨literal, List.mem_cons_of_mem _ member, equality⟩
          · obtain ⟨literal, member, equality⟩ := (inductionHypothesis index).mp liveQuery
            exact ⟨literal, List.mem_cons_of_mem _ member, equality⟩
        · rintro ⟨literal, member, equality⟩
          rcases List.mem_cons.mp member with same | later
          · subst same
            exact Or.inl equality
          · exact Or.inr (Or.inr ((inductionHypothesis index).mpr ⟨literal, later, equality⟩))
      · rw [if_neg headValue]
        simp only [queries_node]
        constructor
        · rintro (same | liveQuery | deadQuery)
          · exact ⟨head, List.mem_cons_self .., same⟩
          · obtain ⟨literal, member, equality⟩ := (inductionHypothesis index).mp liveQuery
            exact ⟨literal, List.mem_cons_of_mem _ member, equality⟩
          · obtain ⟨literal, member, equality⟩ := (deadChain_queries rest index).mp deadQuery
            exact ⟨literal, List.mem_cons_of_mem _ member, equality⟩
        · rintro ⟨literal, member, equality⟩
          rcases List.mem_cons.mp member with same | later
          · subst same
            exact Or.inl equality
          · exact Or.inr (Or.inl ((inductionHypothesis index).mpr ⟨literal, later, equality⟩))

end DecisionTree

namespace Term

variable {inputCount : Nat}

/-- 项的所有文字在某限制下自由。 -/
def AllFreeUnder (restriction : Fin inputCount → Option Bool) (term : Term inputCount) : Prop :=
  ∀ literal ∈ term, restriction literal.index = none

end Term

namespace Dnf

variable {inputCount : Nat}

/-- DNF 的所有文字在某限制下自由。 -/
def AllFreeUnder (restriction : Fin inputCount → Option Bool) (dnf : Dnf inputCount) : Prop :=
  ∀ term ∈ dnf, Term.AllFreeUnder restriction term

/-- 化简后的 DNF 仍在同样的限制下自由。 -/
theorem allFreeUnder_restrictAt {restriction other : Fin inputCount → Option Bool}
    {dnf : Dnf inputCount} (free : AllFreeUnder restriction dnf) :
    AllFreeUnder restriction (Dnf.restrictAt other dnf) := by
  intro term member literal inLiteral
  have classification := Dnf.restrictAt_literals_mem other dnf term member
  rcases classification with empty | ⟨original, originalMember, contained⟩
  · subst empty
    simp at inLiteral
  · exact free original originalMember literal (contained literal inLiteral)

/-- 余下所有项也自由。 -/
theorem allFreeUnder_tail {restriction : Fin inputCount → Option Bool}
    {term : Term inputCount} {rest : Dnf inputCount}
    (free : AllFreeUnder restriction (term :: rest)) : AllFreeUnder restriction rest :=
  fun current member => free current (List.mem_cons_of_mem _ member)

end Dnf

namespace DecisionTree

variable {inputCount : Nat}

/-- 接树中查询的变量来自链或后续 DNF 的树。 -/
theorem graft_queries_free (fuel : Nat)
    (inductionHypothesis : ∀ (restriction : Fin inputCount → Option Bool)
      (dnf : Dnf inputCount), Dnf.AllFreeUnder restriction dnf →
      ∀ index, (fullTreeAux fuel dnf).Queries index → restriction index = none) :
    ∀ (tree : DecisionTree inputCount) (rest : Dnf inputCount)
      (path : Fin inputCount → Option Bool) (restriction : Fin inputCount → Option Bool),
      (∀ index, tree.Queries index → restriction index = none) →
      Dnf.AllFreeUnder restriction rest →
      ∀ index, (graft fuel path tree rest).Queries index → restriction index = none := by
  intro tree
  induction tree with
  | leaf value =>
      intro rest path restriction treeFree restFree index query
      cases value with
      | true =>
          exact absurd query (by simp [graft])
      | false =>
          simp only [graft] at query
          exact inductionHypothesis restriction (Dnf.restrictAt path rest)
            (Dnf.allFreeUnder_restrictAt restFree) index query
  | node position zero one zeroHypothesis oneHypothesis =>
      intro rest path restriction treeFree restFree index query
      simp only [graft, queries_node] at query
      rcases query with same | zeroQuery | oneQuery
      · exact treeFree index (Or.inl same)
      · apply zeroHypothesis rest (Function.update path position false) restriction
        · intro current currentQuery
          exact treeFree current (Or.inr (Or.inl currentQuery))
        · exact restFree
        · exact zeroQuery
      · apply oneHypothesis rest (Function.update path position true) restriction
        · intro current currentQuery
          exact treeFree current (Or.inr (Or.inr currentQuery))
        · exact restFree
        · exact oneQuery

/-- 若 DNF 的所有文字在某限制下自由，全查询树只查询该限制下的自由变量。 -/
theorem fullTreeAux_queries_free (fuel : Nat) :
    ∀ (restriction : Fin inputCount → Option Bool) (dnf : Dnf inputCount),
      Dnf.AllFreeUnder restriction dnf →
      ∀ index, (fullTreeAux fuel dnf).Queries index → restriction index = none := by
  induction fuel with
  | zero =>
      intro restriction dnf free index query
      simp [fullTreeAux] at query
  | succ fuel inductionHypothesis =>
      intro restriction dnf free index query
      cases dnf with
      | nil =>
          simp [fullTreeAux] at query
      | cons term rest =>
          cases term with
          | nil =>
              simp [fullTreeAux] at query
          | cons literal lits =>
              simp only [fullTreeAux] at query
              refine graft_queries_free fuel inductionHypothesis (liveChain (literal :: lits))
                rest (fun _ => none) restriction ?_ (Dnf.allFreeUnder_tail free) index query
              intro current currentQuery
              obtain ⟨found, member, equality⟩ :=
                (liveChain_queries (literal :: lits) current).mp currentQuery
              rw [← equality]
              exact free (literal :: lits) (List.mem_cons_self ..) found member

/-- 限制后的 DNF 的全查询树只查询该限制下的自由变量。 -/
theorem fullTreeAux_queries_free_under_restricted (fuel : Nat)
    (path : Fin inputCount → Option Bool) (rest : Dnf inputCount) :
    ∀ index, (fullTreeAux fuel (Dnf.restrictAt path rest)).Queries index → path index = none := by
  intro index query
  exact fullTreeAux_queries_free fuel path (Dnf.restrictAt path rest)
    (fun term member literal inLiteral =>
      Dnf.restrictAt_literals_none path rest term member literal inLiteral)
    index query

end DecisionTree

end DeltaCircuit.BooleanComplexity
