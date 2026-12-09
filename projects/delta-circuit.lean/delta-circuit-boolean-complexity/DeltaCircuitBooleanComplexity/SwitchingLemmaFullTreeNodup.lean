/-
# Switching Lemma：全查询树路径变量互不相同

`findPath` 从全查询树提取的路径中，每个变量至多出现一次：
链上的文字变量互不相同，而接树后的后续 DNF 已被路径限制，
不再包含已查询的变量。

本文件给出 `Separated` 结构条件与路径 `Nodup` 的推导。
-/
import DeltaCircuitBooleanComplexity.SwitchingLemmaFullTreeQueries

namespace DeltaCircuit.BooleanComplexity

namespace Term

variable {inputCount : Nat}

/-- 化简后的项变量仍互不相同。 -/
theorem nodup_restrictAt (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) :
    ∀ {restricted : Term inputCount},
      restrictAt restriction term = some restricted →
      (term.map Literal.index).Nodup →
      (restricted.map Literal.index).Nodup := by
  intro restricted simplified nodup
  rw [Term.restrictAt_eq_map_freeWithPositions restriction term simplified]
  rw [List.map_map]
  exact Term.freeWithPositions_nodup restriction term nodup

/-- 未被否证的项化简为“自由文字过滤”。 -/
theorem restrictAt_eq_some_filter_of_notFalsified
    (restriction : Fin inputCount → Option Bool) (term : Term inputCount)
    (notFalsified : ¬ FalsifiedBy restriction term) :
    restrictAt restriction term =
      some (term.filter fun literal => restriction literal.index = none) := by
  induction term with
  | nil => rfl
  | cons head rest inductionHypothesis =>
      unfold restrictAt
      cases marked : restriction head.index with
      | none =>
          dsimp only
          have restNotFalsified : ¬ FalsifiedBy restriction rest := by
            intro falsified
            exact notFalsified (by
              rw [FalsifiedBy, falsifiedBy_cons_eq_true_iff]
              exact Or.inr falsified)
          rw [inductionHypothesis restNotFalsified]
          simp [marked]
      | some value =>
          dsimp only
          have same : value = head.value := by
            by_contra different
            have falsified : FalsifiedBy restriction (head :: rest) := by
              rw [FalsifiedBy, falsifiedBy_cons_eq_true_iff]
              left
              rw [marked]
              have equal : (!head.value) = value := Bool.not_eq_of_ne different
              rw [equal]
              simp
            exact notFalsified falsified
          rw [if_pos same]
          have restNotFalsified : ¬ FalsifiedBy restriction rest := by
            intro falsified
            exact notFalsified (by
              rw [FalsifiedBy, falsifiedBy_cons_eq_true_iff]
              exact Or.inr falsified)
          rw [inductionHypothesis restNotFalsified]
          simp [marked]

/-- 过滤保持变量互不相同。 -/
theorem nodup_filter (term : Term inputCount)
    (nodup : (term.map Literal.index).Nodup)
    (predicate : Literal inputCount → Bool) :
    (((term.filter predicate).map Literal.index)).Nodup := by
  induction term with
  | nil => simp
  | cons head rest inductionHypothesis =>
      rw [List.filter_cons]
      have restNodup : (rest.map Literal.index).Nodup :=
        (List.nodup_cons.mp nodup).2
      have restResult := inductionHypothesis restNodup
      by_cases keeps : predicate head
      · rw [if_pos keeps]
        simp only [List.map_cons, List.nodup_cons]
        constructor
        · intro member
          obtain ⟨literal, literalMember, equality⟩ := List.mem_map.mp member
          have headNotMem : head.index ∉ rest.map Literal.index :=
            (List.nodup_cons.mp nodup).1
          exact headNotMem (List.mem_map.mpr
            ⟨literal, List.mem_of_mem_filter literalMember, equality⟩)
        · exact restResult
      · rw [if_neg keeps]
        exact restResult

end Term

namespace Dnf

variable {inputCount : Nat}

/-- DNF 中每个项的变量互不相同。 -/
def TermsNodup (dnf : Dnf inputCount) : Prop :=
  ∀ term ∈ dnf, (term.map Literal.index).Nodup

/-- 化简后的 DNF 仍保持项内变量互不相同。 -/
theorem termsNodup_restrictAt (restriction : Fin inputCount → Option Bool)
    (dnf : Dnf inputCount) (nodup : TermsNodup dnf) :
    TermsNodup (Dnf.restrictAt restriction dnf) := by
  induction dnf with
  | nil => simp [TermsNodup]
  | cons term rest inductionHypothesis =>
      unfold Dnf.restrictAt
      cases simplified : Term.restrictAt restriction term with
      | none =>
          intro current member
          exact inductionHypothesis
            (fun other otherMember => nodup other (List.mem_cons_of_mem _ otherMember))
            current member
      | some restricted =>
          cases restricted with
          | nil => simp [TermsNodup]
          | cons literal lits =>
              intro current member
              rcases List.mem_cons.mp member with same | later
              · subst same
                have notFalsified : ¬ Term.FalsifiedBy restriction term := by
                  intro falsified
                  rw [(Term.restrictAt_none_iff_falsifiedBy restriction term).mpr falsified]
                    at simplified
                  simp at simplified
                have filter :=
                  Term.restrictAt_eq_some_filter_of_notFalsified restriction term notFalsified
                rw [filter] at simplified
                have equality : literal :: lits =
                    term.filter (fun entry => restriction entry.index = none) :=
                  (Option.some.inj simplified).symm
                rw [equality]
                exact Term.nodup_filter term (nodup term (List.mem_cons_self ..)) _
              · exact inductionHypothesis
                  (fun other otherMember => nodup other (List.mem_cons_of_mem _ otherMember))
                  current later

end Dnf

namespace DecisionTree

variable {inputCount : Nat}

/-- 结构条件：每个节点查询的变量不出现在其子树路径中，且子树递归满足。 -/
def Separated : DecisionTree inputCount → Prop
  | .leaf _ => True
  | .node index zero one =>
      zero.Separated ∧ one.Separated ∧
        (∀ (depth : Nat) (path : List (Fin inputCount × Bool)),
          findPath depth zero = some path → ∀ entry ∈ path, entry.1 ≠ index) ∧
        (∀ (depth : Nat) (path : List (Fin inputCount × Bool)),
          findPath depth one = some path → ∀ entry ∈ path, entry.1 ≠ index)

/-- 路径中的每个查询变量都出现在树中。 -/
theorem findPath_queries (depth : Nat) (tree : DecisionTree inputCount)
    {path : List (Fin inputCount × Bool)}
    (found : findPath depth tree = some path) :
    ∀ entry ∈ path, tree.Queries entry.1 := by
  induction depth generalizing tree path with
  | zero =>
      simp only [findPath, Option.some.injEq] at found
      subst found
      intro entry member
      simp at member
  | succ depth inductionHypothesis =>
      cases tree with
      | leaf value => simp [findPath] at found
      | node index zero one =>
          unfold findPath at found
          cases zeroFound : findPath depth zero with
          | some zeroPath =>
              rw [zeroFound] at found
              simp only [Option.some.injEq] at found
              subst found
              intro entry member
              rcases List.mem_cons.mp member with same | later
              · subst same
                exact Or.inl rfl
              · exact Or.inr (Or.inl (inductionHypothesis zero zeroFound entry later))
          | none =>
              rw [zeroFound] at found
              cases oneFound : findPath depth one with
              | some onePath =>
                  rw [oneFound] at found
                  simp only [Option.some.injEq] at found
                  subst found
                  intro entry member
                  rcases List.mem_cons.mp member with same | later
                  · subst same
                    exact Or.inl rfl
                  · exact Or.inr (Or.inr (inductionHypothesis one oneFound entry later))
              | none => simp [oneFound] at found

/-- 满足结构条件的树，其提取路径的变量互不相同。 -/
theorem separated_findPath_nodup (tree : DecisionTree inputCount)
    (separated : tree.Separated) :
    ∀ {depth : Nat} {path : List (Fin inputCount × Bool)},
      findPath depth tree = some path → (path.map Prod.fst).Nodup := by
  induction tree with
  | leaf value =>
      intro depth path found
      cases depth with
      | zero =>
          simp only [findPath, Option.some.injEq] at found
          subst found
          simp
      | succ depth => simp [findPath] at found
  | node index zero one zeroHypothesis oneHypothesis =>
      obtain ⟨zeroSeparated, oneSeparated, zeroAvoid, oneAvoid⟩ := separated
      intro depth path found
      cases depth with
      | zero =>
          simp only [findPath, Option.some.injEq] at found
          subst found
          simp
      | succ depth =>
          unfold findPath at found
          cases zeroFound : findPath depth zero with
          | some zeroPath =>
              rw [zeroFound] at found
              simp only [Option.some.injEq] at found
              subst found
              simp only [List.map_cons, List.nodup_cons]
              constructor
              · intro member
                obtain ⟨entry, entryMember, equality⟩ := List.mem_map.mp member
                have avoid := zeroAvoid depth zeroPath zeroFound entry entryMember
                rw [equality] at avoid
                exact avoid rfl
              · exact zeroHypothesis zeroSeparated zeroFound
          | none =>
              rw [zeroFound] at found
              cases oneFound : findPath depth one with
              | some onePath =>
                  rw [oneFound] at found
                  simp only [Option.some.injEq] at found
                  subst found
                  simp only [List.map_cons, List.nodup_cons]
                  constructor
                  · intro member
                    obtain ⟨entry, entryMember, equality⟩ := List.mem_map.mp member
                    have avoid := oneAvoid depth onePath oneFound entry entryMember
                    rw [equality] at avoid
                    exact avoid rfl
                  · exact oneHypothesis oneSeparated oneFound
              | none => simp [oneFound] at found

/-- 链满足结构条件。 -/
theorem deadChain_separated (term : Term inputCount)
    (nodup : (term.map Literal.index).Nodup) : (deadChain term).Separated := by
  induction term with
  | nil => simp [deadChain, Separated]
  | cons head rest inductionHypothesis =>
      have headNotMem : head.index ∉ rest.map Literal.index :=
        (List.nodup_cons.mp nodup).1
      have restNodup : (rest.map Literal.index).Nodup :=
        (List.nodup_cons.mp nodup).2
      have restSeparated := inductionHypothesis restNodup
      simp only [deadChain, Separated]
      refine ⟨restSeparated, restSeparated, ?_, ?_⟩
      · intro depth path found entry member
        have query := findPath_queries depth (deadChain rest) found entry member
        obtain ⟨literal, literalMember, equality⟩ := (deadChain_queries rest entry.1).mp query
        intro sameIndex
        exact headNotMem (List.mem_map.mpr
          ⟨literal, literalMember, equality.trans sameIndex⟩)
      · intro depth path found entry member
        have query := findPath_queries depth (deadChain rest) found entry member
        obtain ⟨literal, literalMember, equality⟩ := (deadChain_queries rest entry.1).mp query
        intro sameIndex
        exact headNotMem (List.mem_map.mpr
          ⟨literal, literalMember, equality.trans sameIndex⟩)

/-- 活链满足结构条件。 -/
theorem liveChain_separated (term : Term inputCount)
    (nodup : (term.map Literal.index).Nodup) : (liveChain term).Separated := by
  induction term with
  | nil => simp [liveChain, Separated]
  | cons head rest inductionHypothesis =>
      have headNotMem : head.index ∉ rest.map Literal.index :=
        (List.nodup_cons.mp nodup).1
      have restNodup : (rest.map Literal.index).Nodup :=
        (List.nodup_cons.mp nodup).2
      have restLiveSeparated := inductionHypothesis restNodup
      have restDeadSeparated := deadChain_separated rest restNodup
      have avoidLive : ∀ (depth : Nat) (path : List (Fin inputCount × Bool)),
          findPath depth (liveChain rest) = some path → ∀ entry ∈ path, entry.1 ≠ head.index := by
        intro depth path found entry member
        have query := findPath_queries depth (liveChain rest) found entry member
        obtain ⟨literal, literalMember, equality⟩ := (liveChain_queries rest entry.1).mp query
        intro sameIndex
        exact headNotMem (List.mem_map.mpr
          ⟨literal, literalMember, equality.trans sameIndex⟩)
      have avoidDead : ∀ (depth : Nat) (path : List (Fin inputCount × Bool)),
          findPath depth (deadChain rest) = some path → ∀ entry ∈ path, entry.1 ≠ head.index := by
        intro depth path found entry member
        have query := findPath_queries depth (deadChain rest) found entry member
        obtain ⟨literal, literalMember, equality⟩ := (deadChain_queries rest entry.1).mp query
        intro sameIndex
        exact headNotMem (List.mem_map.mpr
          ⟨literal, literalMember, equality.trans sameIndex⟩)
      rw [liveChain]
      by_cases headValue : head.value
      · rw [if_pos headValue]
        exact ⟨restDeadSeparated, restLiveSeparated, avoidDead, avoidLive⟩
      · rw [if_neg headValue]
        exact ⟨restLiveSeparated, restDeadSeparated, avoidLive, avoidDead⟩

/-- 死链接树不查询路径已固定的变量。 -/
theorem graft_deadChain_queries_avoid (fuel : Nat) (tailDnf : Dnf inputCount) :
    ∀ (term : Term inputCount) (position : Fin inputCount)
      (path : Fin inputCount → Option Bool),
      (∀ index, (deadChain term).Queries index → index ≠ position) →
      path position ≠ none →
      ∀ index, (graft fuel path (deadChain term) tailDnf).Queries index →
        index ≠ position := by
  intro term
  induction term with
  | nil =>
      intro position path chainAvoid fixed index query
      simp only [deadChain, graft] at query
      have free := fullTreeAux_queries_free_under_restricted fuel path tailDnf index query
      intro same
      rw [same] at free
      exact fixed free
  | cons head tail inductionHypothesis =>
      intro position path chainAvoid fixed index query
      have headAvoid : head.index ≠ position :=
        chainAvoid head.index (by simp [deadChain])
      have tailAvoid : ∀ current, (deadChain tail).Queries current → current ≠ position := by
        intro current currentQuery
        exact chainAvoid current (by
          simp only [deadChain, queries_node]
          exact Or.inr (Or.inl currentQuery))
      have fixedFalse : Function.update path head.index false position ≠ none := by
        intro empty
        rw [Function.update_of_ne headAvoid.symm] at empty
        exact fixed empty
      have fixedTrue : Function.update path head.index true position ≠ none := by
        intro empty
        rw [Function.update_of_ne headAvoid.symm] at empty
        exact fixed empty
      rw [deadChain, graft, queries_node] at query
      rcases query with same | leftQuery | rightQuery
      · intro equal
        exact headAvoid (same.trans equal)
      · exact inductionHypothesis position (Function.update path head.index false)
          tailAvoid fixedFalse index leftQuery
      · exact inductionHypothesis position (Function.update path head.index true)
          tailAvoid fixedTrue index rightQuery

/-- 活链接树不查询路径已固定的变量。 -/
theorem graft_liveChain_queries_avoid (fuel : Nat) (tailDnf : Dnf inputCount) :
    ∀ (term : Term inputCount) (position : Fin inputCount)
      (path : Fin inputCount → Option Bool),
      (∀ index, (liveChain term).Queries index → index ≠ position) →
      path position ≠ none →
      ∀ index, (graft fuel path (liveChain term) tailDnf).Queries index →
        index ≠ position := by
  intro term
  induction term with
  | nil =>
      intro position path chainAvoid fixed index query
      exact absurd query (by simp [liveChain, graft])
  | cons head tail inductionHypothesis =>
      intro position path chainAvoid fixed index query
      have headAvoid : head.index ≠ position :=
        chainAvoid head.index (by
          rw [liveChain]
          by_cases headValue : head.value <;> simp [headValue])
      have deadTailAvoid : ∀ current, (deadChain tail).Queries current → current ≠ position := by
        intro current currentQuery
        apply chainAvoid current
        rw [liveChain]
        by_cases headValue : head.value
        · rw [if_pos headValue]
          simp only [queries_node]
          exact Or.inr (Or.inl currentQuery)
        · rw [if_neg headValue]
          simp only [queries_node]
          exact Or.inr (Or.inr currentQuery)
      have liveTailAvoid : ∀ current, (liveChain tail).Queries current → current ≠ position := by
        intro current currentQuery
        apply chainAvoid current
        rw [liveChain]
        by_cases headValue : head.value
        · rw [if_pos headValue]
          simp only [queries_node]
          exact Or.inr (Or.inr currentQuery)
        · rw [if_neg headValue]
          simp only [queries_node]
          exact Or.inr (Or.inl currentQuery)
      have fixedFalse : Function.update path head.index false position ≠ none := by
        intro empty
        rw [Function.update_of_ne headAvoid.symm] at empty
        exact fixed empty
      have fixedTrue : Function.update path head.index true position ≠ none := by
        intro empty
        rw [Function.update_of_ne headAvoid.symm] at empty
        exact fixed empty
      by_cases headValue : head.value
      · rw [liveChain, if_pos headValue] at query
        simp only [graft, queries_node] at query
        rcases query with same | leftQuery | rightQuery
        · intro equal
          exact headAvoid (same.trans equal)
        · exact graft_deadChain_queries_avoid fuel tailDnf tail position
            (Function.update path head.index false) deadTailAvoid fixedFalse index leftQuery
        · exact inductionHypothesis position (Function.update path head.index true)
            liveTailAvoid fixedTrue index rightQuery
      · rw [liveChain, if_neg headValue] at query
        simp only [graft, queries_node] at query
        rcases query with same | leftQuery | rightQuery
        · intro equal
          exact headAvoid (same.trans equal)
        · exact inductionHypothesis position (Function.update path head.index false)
            liveTailAvoid fixedFalse index leftQuery
        · exact graft_deadChain_queries_avoid fuel tailDnf tail position
            (Function.update path head.index true) deadTailAvoid fixedTrue index rightQuery

/-- 链上的变量都在路径下自由，且路径未固定该链首变量时，链与接树都满足结构条件。 -/
theorem graft_chains_separated (fuel : Nat) (tailDnf : Dnf inputCount)
    (contSeparated : ∀ path : Fin inputCount → Option Bool,
      Separated (fullTreeAux fuel (Dnf.restrictAt path tailDnf))) :
    ∀ (term : Term inputCount) (path : Fin inputCount → Option Bool),
      (term.map Literal.index).Nodup →
      (∀ literal ∈ term, path literal.index = none) →
      Separated (graft fuel path (liveChain term) tailDnf) ∧
      Separated (graft fuel path (deadChain term) tailDnf) := by
  intro term
  induction term with
  | nil =>
      intro path nodup free
      constructor
      · simp only [liveChain, graft, Separated]
      · simp only [deadChain, graft]
        exact contSeparated path
  | cons head tail inductionHypothesis =>
      intro path nodup free
      have headNotMem : head.index ∉ tail.map Literal.index :=
        (List.nodup_cons.mp nodup).1
      have tailNodup : (tail.map Literal.index).Nodup :=
        (List.nodup_cons.mp nodup).2
      have tailFree : ∀ literal ∈ tail, path literal.index = none :=
        fun literal member => free literal (List.mem_cons_of_mem _ member)
      have liveAvoid : ∀ other, (liveChain tail).Queries other → other ≠ head.index := by
        intro other query same
        obtain ⟨literal, member, equality⟩ := (liveChain_queries tail other).mp query
        exact headNotMem (List.mem_map.mpr ⟨literal, member, equality.trans same⟩)
      have deadAvoid : ∀ other, (deadChain tail).Queries other → other ≠ head.index := by
        intro other query same
        obtain ⟨literal, member, equality⟩ := (deadChain_queries tail other).mp query
        exact headNotMem (List.mem_map.mpr ⟨literal, member, equality.trans same⟩)
      have tailFreeUpdated : ∀ (branch : Bool) (literal : Literal inputCount),
          literal ∈ tail →
            Function.update path head.index (some branch) literal.index = none := by
        intro branch literal member
        have avoid : literal.index ≠ head.index := by
          intro same
          exact headNotMem (List.mem_map.mpr ⟨literal, member, same⟩)
        rw [Function.update_of_ne avoid]
        exact tailFree literal member
      have liveChild : ∀ branch : Bool,
          Separated (graft fuel (Function.update path head.index (some branch))
            (liveChain tail) tailDnf) ∧
            (∀ (depth : Nat) (path' : List (Fin inputCount × Bool)),
              findPath depth
                (graft fuel (Function.update path head.index (some branch))
                  (liveChain tail) tailDnf) =
                some path' → ∀ entry ∈ path', entry.1 ≠ head.index) := by
        intro branch
        obtain ⟨separated, _⟩ := inductionHypothesis
          (Function.update path head.index (some branch)) tailNodup (tailFreeUpdated branch)
        refine ⟨separated, ?_⟩
        intro depth path' found entry member
        exact graft_liveChain_queries_avoid fuel tailDnf tail head.index
          (Function.update path head.index (some branch)) liveAvoid (by simp) entry.1
          (findPath_queries depth _ found entry member)
      have deadChild : ∀ branch : Bool,
          Separated (graft fuel (Function.update path head.index (some branch))
            (deadChain tail) tailDnf) ∧
            (∀ (depth : Nat) (path' : List (Fin inputCount × Bool)),
              findPath depth
                (graft fuel (Function.update path head.index (some branch))
                  (deadChain tail) tailDnf) =
                some path' → ∀ entry ∈ path', entry.1 ≠ head.index) := by
        intro branch
        obtain ⟨_, separated⟩ := inductionHypothesis
          (Function.update path head.index (some branch)) tailNodup (tailFreeUpdated branch)
        refine ⟨separated, ?_⟩
        intro depth path' found entry member
        exact graft_deadChain_queries_avoid fuel tailDnf tail head.index
          (Function.update path head.index (some branch)) deadAvoid (by simp) entry.1
          (findPath_queries depth _ found entry member)
      rw [liveChain]
      by_cases headValue : head.value
      · rw [if_pos headValue]
        constructor
        · simp only [graft, Separated]
          exact ⟨(deadChild false).1, (liveChild true).1, (deadChild false).2, (liveChild true).2⟩
        · simp only [deadChain, graft, Separated]
          exact ⟨(deadChild false).1, (deadChild true).1, (deadChild false).2, (deadChild true).2⟩
      · rw [if_neg headValue]
        constructor
        · simp only [graft, Separated]
          exact ⟨(liveChild false).1, (deadChild true).1, (liveChild false).2, (deadChild true).2⟩
        · simp only [deadChain, graft, Separated]
          exact ⟨(deadChild false).1, (deadChild true).1, (deadChild false).2, (deadChild true).2⟩

/-- 项内变量互不相同时，全查询树满足结构条件。 -/
theorem fullTreeAux_separated (fuel : Nat) :
    ∀ (dnf : Dnf inputCount), Dnf.TermsNodup dnf →
      (fullTreeAux fuel dnf).Separated := by
  induction fuel with
  | zero =>
      intro dnf nodup
      simp [fullTreeAux, Separated]
  | succ fuel inductionHypothesis =>
      intro dnf nodup
      cases dnf with
      | nil => simp [fullTreeAux, Separated]
      | cons term rest =>
          cases term with
          | nil => simp [fullTreeAux, Separated]
          | cons literal lits =>
              simp only [fullTreeAux]
              have termNodup : ((literal :: lits).map Literal.index).Nodup :=
                nodup (literal :: lits) (List.mem_cons_self ..)
              have restNodup : Dnf.TermsNodup rest :=
                fun current member => nodup current (List.mem_cons_of_mem _ member)
              have contSeparated : ∀ path : Fin inputCount → Option Bool,
                  Separated (fullTreeAux fuel (Dnf.restrictAt path rest)) := by
                intro path
                exact inductionHypothesis (Dnf.restrictAt path rest)
                  (Dnf.termsNodup_restrictAt path rest restNodup)
              exact (graft_chains_separated fuel rest contSeparated (literal :: lits)
                (fun _ => none) termNodup (fun literal member => rfl)).1

/-- 全查询树提取的路径变量互不相同。 -/
theorem fullTree_nodup_path (dnf : Dnf inputCount) (nodup : Dnf.TermsNodup dnf)
    {depth : Nat} {path : List (Fin inputCount × Bool)}
    (found : findPath depth (fullTree dnf) = some path) :
    (path.map Prod.fst).Nodup :=
  separated_findPath_nodup (fullTree dnf)
    (fullTreeAux_separated (dnf.length + 1) dnf nodup) found

end DecisionTree

end DeltaCircuit.BooleanComplexity
