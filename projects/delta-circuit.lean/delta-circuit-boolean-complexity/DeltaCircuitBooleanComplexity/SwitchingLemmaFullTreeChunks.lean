/-
# Switching Lemma：全查询树路径的块分解

全查询树中，一个项的全部文字被依次查询，形成“块”。
若路径长度超过该块长度，剩余路径落在后续 DNF 的全查询树中，
且后续 DNF 已按块上的赋值限制。

本文件给出 `findPath` 沿链的块分解，是编码器与解码器互逆的核心。
-/
import DeltaCircuitBooleanComplexity.SwitchingLemmaFullTreeNodup

namespace DeltaCircuit.BooleanComplexity

namespace DecisionTree

variable {inputCount : Nat}

/-- 依次施加路径上的赋值。 -/
def updateAll (path : Fin inputCount → Option Bool) :
    List (Fin inputCount × Bool) → (Fin inputCount → Option Bool)
  | [] => path
  | entry :: rest => updateAll (Function.update path entry.1 (some entry.2)) rest

@[simp] theorem updateAll_nil (path : Fin inputCount → Option Bool) :
    updateAll path (inputCount := inputCount) [] = path := rfl

theorem updateAll_cons (path : Fin inputCount → Option Bool)
    (entry : Fin inputCount × Bool) (rest : List (Fin inputCount × Bool)) :
    updateAll path (entry :: rest) =
      updateAll (Function.update path entry.1 (some entry.2)) rest := rfl

/-- 逐段更新不改变未出现变量的值。 -/
theorem updateAll_of_not_mem (path : Fin inputCount → Option Bool)
    (rest : List (Fin inputCount × Bool)) (index : Fin inputCount)
    (absent : index ∉ rest.map Prod.fst) :
    updateAll path rest index = path index := by
  induction rest generalizing path with
  | nil => rfl
  | cons entry tail inductionHypothesis =>
      have different : index ≠ entry.1 := by
        intro same
        apply absent
        rw [same]
        exact List.mem_cons_self ..
      have tailAbsent : index ∉ tail.map Prod.fst :=
        fun member => absent (List.mem_cons_of_mem _ member)
      rw [updateAll_cons, inductionHypothesis _ tailAbsent, Function.update_of_ne different]

/-- 首条目变量不在尾部时，逐段更新在首条目变量上取首条目值。 -/
theorem updateAll_cons_of_not_mem (path : Fin inputCount → Option Bool)
    (head : Fin inputCount × Bool) (rest : List (Fin inputCount × Bool))
    (absent : head.1 ∉ rest.map Prod.fst) :
    updateAll path (head :: rest) head.1 = some head.2 := by
  rw [updateAll_cons,
    updateAll_of_not_mem (Function.update path head.1 (some head.2)) rest head.1 absent]
  exact Function.update_self ..

/-- 变量互不相同的条目表中，逐段更新把条目变量固定为对应值。 -/
theorem updateAll_of_mem (path : Fin inputCount → Option Bool)
    (entries : List (Fin inputCount × Bool)) (index : Fin inputCount) (value : Bool)
    (nodup : (entries.map Prod.fst).Nodup) (member : (index, value) ∈ entries) :
    updateAll path entries index = some value := by
  induction entries generalizing path with
  | nil => simp at member
  | cons head tail inductionHypothesis =>
      obtain ⟨headIndex, headValue⟩ := head
      have headNotMem : headIndex ∉ tail.map Prod.fst := (List.nodup_cons.mp nodup).1
      have tailNodup : (tail.map Prod.fst).Nodup := (List.nodup_cons.mp nodup).2
      rw [updateAll_cons]
      rcases List.mem_cons.mp member with same | later
      · obtain ⟨sameIndex, sameValue⟩ := Prod.mk.inj same
        subst sameIndex
        subst sameValue
        rw [updateAll_of_not_mem (Function.update path index (some value)) tail index headNotMem,
          Function.update_self]
      · exact inductionHypothesis (Function.update path headIndex (some headValue)) tailNodup later

/-- 死链的路径先把项的全部文字查一遍，再进入后续 DNF 的树。 -/
theorem graft_deadChain_findPath (fuel : Nat) (term : Term inputCount)
    (rest : Dnf inputCount) :
    ∀ (path : Fin inputCount → Option Bool) (depth : Nat)
      (found : List (Fin inputCount × Bool)),
      findPath depth (graft fuel path (deadChain term) rest) = some found →
      (∀ j, j < depth → j < term.length →
        ∃ (literal : Literal inputCount) (value : Bool),
          term[j]? = some literal ∧ found[j]? = some (literal.index, value)) ∧
      (term.length < depth →
        findPath (depth - term.length)
          (fullTreeAux fuel (Dnf.restrictAt
            (updateAll path (found.take term.length)) rest)) =
          some (found.drop term.length)) := by
  induction term with
  | nil =>
      intro path depth found foundPath
      simp only [deadChain, graft] at foundPath
      constructor
      · intro j _ impossible
        simp at impossible
      · intro _
        simpa using foundPath
  | cons head tail inductionHypothesis =>
      intro path depth found foundPath
      cases depth with
      | zero =>
          simp only [findPath, Option.some.injEq] at foundPath
          subst foundPath
          constructor
          · intro j impossible
            omega
          · intro impossible
            omega
      | succ depth =>
          simp only [deadChain, graft] at foundPath
          unfold findPath at foundPath
          cases left : findPath depth
              (graft fuel (Function.update path head.index (some false)) (deadChain tail) rest) with
          | some leftPath =>
              rw [left] at foundPath
              simp only [Option.some.injEq] at foundPath
              subst foundPath
              obtain ⟨entries, continuation⟩ := inductionHypothesis
                (Function.update path head.index (some false)) depth leftPath left
              constructor
              · intro j jDepth jLength
                cases j with
                | zero =>
                    exact ⟨head, false, rfl, rfl⟩
                | succ j =>
                    obtain ⟨literal, value, termEq, foundEq⟩ :=
                      entries j (by omega) (by simpa using jLength)
                    exact ⟨literal, value, by simpa using termEq, by simpa using foundEq⟩
              · intro lengthLt
                have tailLt : tail.length < depth := by
                  simp only [List.length_cons] at lengthLt
                  omega
                simpa [updateAll, List.take_succ_cons, List.drop_succ_cons]
                  using continuation tailLt
          | none =>
              rw [left] at foundPath
              cases right : findPath depth
                  (graft fuel (Function.update path head.index (some true)) (deadChain tail) rest) with
              | some rightPath =>
                  rw [right] at foundPath
                  simp only [Option.some.injEq] at foundPath
                  subst foundPath
                  obtain ⟨entries, continuation⟩ := inductionHypothesis
                    (Function.update path head.index (some true)) depth rightPath right
                  constructor
                  · intro j jDepth jLength
                    cases j with
                    | zero =>
                        exact ⟨head, true, rfl, rfl⟩
                    | succ j =>
                        obtain ⟨literal, value, termEq, foundEq⟩ :=
                          entries j (by omega) (by simpa using jLength)
                        exact ⟨literal, value, by simpa using termEq, by simpa using foundEq⟩
                  · intro lengthLt
                    have tailLt : tail.length < depth := by
                      simp only [List.length_cons] at lengthLt
                      omega
                    simpa [updateAll, List.take_succ_cons, List.drop_succ_cons]
                      using continuation tailLt
              | none => simp [right] at foundPath

/-- 活链的路径先把项的全部文字查一遍，再进入后续 DNF 的树。 -/
theorem graft_liveChain_findPath (fuel : Nat) (term : Term inputCount)
    (rest : Dnf inputCount) :
    ∀ (path : Fin inputCount → Option Bool) (depth : Nat)
      (found : List (Fin inputCount × Bool)),
      findPath depth (graft fuel path (liveChain term) rest) = some found →
      (∀ j, j < depth → j < term.length →
        ∃ (literal : Literal inputCount) (value : Bool),
          term[j]? = some literal ∧ found[j]? = some (literal.index, value)) ∧
      (term.length < depth →
        findPath (depth - term.length)
          (fullTreeAux fuel (Dnf.restrictAt
            (updateAll path (found.take term.length)) rest)) =
          some (found.drop term.length)) := by
  induction term with
  | nil =>
      intro path depth found foundPath
      simp only [liveChain, graft] at foundPath
      constructor
      · intro j _ impossible
        simp at impossible
      · intro positive
        cases depth with
        | zero => omega
        | succ depth => simp [findPath] at foundPath
  | cons head tail inductionHypothesis =>
      intro path depth found foundPath
      cases depth with
      | zero =>
          simp only [findPath, Option.some.injEq] at foundPath
          subst foundPath
          constructor
          · intro j impossible
            omega
          · intro impossible
            omega
      | succ depth =>
          rw [liveChain] at foundPath
          by_cases headValue : head.value
          · rw [if_pos headValue] at foundPath
            simp only [graft] at foundPath
            unfold findPath at foundPath
            cases left : findPath depth
                (graft fuel (Function.update path head.index (some false)) (deadChain tail) rest) with
            | some leftPath =>
                rw [left] at foundPath
                simp only [Option.some.injEq] at foundPath
                subst foundPath
                obtain ⟨entries, continuation⟩ :=
                  graft_deadChain_findPath fuel tail rest
                    (Function.update path head.index (some false)) depth leftPath left
                constructor
                · intro j jDepth jLength
                  cases j with
                  | zero =>
                      exact ⟨head, false, rfl, rfl⟩
                  | succ j =>
                      obtain ⟨literal, value, termEq, foundEq⟩ :=
                        entries j (by omega) (by simpa using jLength)
                      exact ⟨literal, value, by simpa using termEq, by simpa using foundEq⟩
                · intro lengthLt
                  have tailLt : tail.length < depth := by
                    simp only [List.length_cons] at lengthLt
                    omega
                  simpa [updateAll, List.take_succ_cons, List.drop_succ_cons]
                    using continuation tailLt
            | none =>
                rw [left] at foundPath
                cases right : findPath depth
                    (graft fuel (Function.update path head.index (some true)) (liveChain tail) rest) with
                | some rightPath =>
                    rw [right] at foundPath
                    simp only [Option.some.injEq] at foundPath
                    subst foundPath
                    obtain ⟨entries, continuation⟩ :=
                      inductionHypothesis (Function.update path head.index (some true))
                        depth rightPath right
                    constructor
                    · intro j jDepth jLength
                      cases j with
                      | zero =>
                          exact ⟨head, true, rfl, rfl⟩
                      | succ j =>
                          obtain ⟨literal, value, termEq, foundEq⟩ :=
                            entries j (by omega) (by simpa using jLength)
                          exact ⟨literal, value, by simpa using termEq, by simpa using foundEq⟩
                    · intro lengthLt
                      have tailLt : tail.length < depth := by
                        simp only [List.length_cons] at lengthLt
                        omega
                      simpa [updateAll, List.take_succ_cons, List.drop_succ_cons]
                        using continuation tailLt
                | none => simp [right] at foundPath
          · rw [if_neg headValue] at foundPath
            simp only [graft] at foundPath
            unfold findPath at foundPath
            cases left : findPath depth
                (graft fuel (Function.update path head.index (some false)) (liveChain tail) rest) with
            | some leftPath =>
                rw [left] at foundPath
                simp only [Option.some.injEq] at foundPath
                subst foundPath
                obtain ⟨entries, continuation⟩ :=
                  inductionHypothesis (Function.update path head.index (some false))
                    depth leftPath left
                constructor
                · intro j jDepth jLength
                  cases j with
                  | zero =>
                      exact ⟨head, false, rfl, rfl⟩
                  | succ j =>
                      obtain ⟨literal, value, termEq, foundEq⟩ :=
                        entries j (by omega) (by simpa using jLength)
                      exact ⟨literal, value, by simpa using termEq, by simpa using foundEq⟩
                · intro lengthLt
                  have tailLt : tail.length < depth := by
                    simp only [List.length_cons] at lengthLt
                    omega
                  simpa [updateAll, List.take_succ_cons, List.drop_succ_cons]
                    using continuation tailLt
            | none =>
                rw [left] at foundPath
                cases right : findPath depth
                    (graft fuel (Function.update path head.index (some true)) (deadChain tail) rest) with
                | some rightPath =>
                    rw [right] at foundPath
                    simp only [Option.some.injEq] at foundPath
                    subst foundPath
                    obtain ⟨entries, continuation⟩ :=
                      graft_deadChain_findPath fuel tail rest
                        (Function.update path head.index (some true)) depth rightPath right
                    constructor
                    · intro j jDepth jLength
                      cases j with
                      | zero =>
                          exact ⟨head, true, rfl, rfl⟩
                      | succ j =>
                          obtain ⟨literal, value, termEq, foundEq⟩ :=
                            entries j (by omega) (by simpa using jLength)
                          exact ⟨literal, value, by simpa using termEq, by simpa using foundEq⟩
                    · intro lengthLt
                      have tailLt : tail.length < depth := by
                        simp only [List.length_cons] at lengthLt
                        omega
                      simpa [updateAll, List.take_succ_cons, List.drop_succ_cons]
                        using continuation tailLt
                | none => simp [right] at foundPath

/-- 活链路径越过整项时，路径值否证该项。 -/
theorem graft_liveChain_falsified (fuel : Nat) (term : Term inputCount)
    (rest : Dnf inputCount) :
    ∀ (path : Fin inputCount → Option Bool) (depth : Nat)
      (found : List (Fin inputCount × Bool)),
      findPath depth (graft fuel path (liveChain term) rest) = some found →
      (found.map Prod.fst).Nodup →
      term.length < depth →
      Term.FalsifiedBy (updateAll path (found.take term.length)) term := by
  induction term with
  | nil =>
      intro path depth found foundPath nodup lengthLt
      simp only [liveChain, graft] at foundPath
      cases depth with
      | zero => omega
      | succ depth => simp [findPath] at foundPath
  | cons head tail inductionHypothesis =>
      intro path depth found foundPath nodup lengthLt
      cases depth with
      | zero => omega
      | succ depth =>
          rw [liveChain] at foundPath
          by_cases headValue : head.value
          · rw [if_pos headValue] at foundPath
            simp only [graft] at foundPath
            unfold findPath at foundPath
            cases left : findPath depth
                (graft fuel (Function.update path head.index (some false)) (deadChain tail) rest) with
            | some leftPath =>
                rw [left] at foundPath
                simp only [Option.some.injEq] at foundPath
                subst foundPath
                have headNotLater : head.index ∉ leftPath.map Prod.fst :=
                  (List.nodup_cons.mp nodup).1
                have headNotTaken : head.index ∉ (leftPath.take tail.length).map Prod.fst :=
                  fun member => headNotLater
                    (List.mem_of_mem_take (by simpa [List.map_take] using member))
                have takeEq : ((head.index, false) :: leftPath).take (head :: tail).length =
                    (head.index, false) :: leftPath.take tail.length := by
                  rw [List.length_cons, List.take_succ_cons]
                rw [takeEq, updateAll_cons]
                apply Term.falsifiedBy_cons_of_fixed
                rw [updateAll_of_not_mem (Function.update path head.index (some false))
                  (leftPath.take tail.length) head.index headNotTaken, Function.update_self,
                  headValue]
                rfl
            | none =>
                rw [left] at foundPath
                cases right : findPath depth
                    (graft fuel (Function.update path head.index (some true)) (liveChain tail) rest) with
                | some rightPath =>
                    rw [right] at foundPath
                    simp only [Option.some.injEq] at foundPath
                    subst foundPath
                    have tailLt : tail.length < depth := by
                      simp only [List.length_cons] at lengthLt
                      omega
                    have rightNodup : (rightPath.map Prod.fst).Nodup :=
                      (List.nodup_cons.mp nodup).2
                    have falsified := inductionHypothesis
                      (Function.update path head.index (some true)) depth rightPath right
                      rightNodup tailLt
                    have takeEq : ((head.index, true) :: rightPath).take (head :: tail).length =
                        (head.index, true) :: rightPath.take tail.length := by
                      rw [List.length_cons, List.take_succ_cons]
                    rw [takeEq, updateAll_cons]
                    exact Term.falsifiedBy_cons_of_tail falsified
                | none => simp [right] at foundPath
          · rw [if_neg headValue] at foundPath
            simp only [graft] at foundPath
            unfold findPath at foundPath
            cases left : findPath depth
                (graft fuel (Function.update path head.index (some false)) (liveChain tail) rest) with
            | some leftPath =>
                rw [left] at foundPath
                simp only [Option.some.injEq] at foundPath
                subst foundPath
                have tailLt : tail.length < depth := by
                  simp only [List.length_cons] at lengthLt
                  omega
                have leftNodup : (leftPath.map Prod.fst).Nodup :=
                  (List.nodup_cons.mp nodup).2
                have falsified := inductionHypothesis
                  (Function.update path head.index (some false)) depth leftPath left
                  leftNodup tailLt
                have takeEq : ((head.index, false) :: leftPath).take (head :: tail).length =
                    (head.index, false) :: leftPath.take tail.length := by
                  rw [List.length_cons, List.take_succ_cons]
                rw [takeEq, updateAll_cons]
                exact Term.falsifiedBy_cons_of_tail falsified
            | none =>
                rw [left] at foundPath
                cases right : findPath depth
                    (graft fuel (Function.update path head.index (some true)) (deadChain tail) rest) with
                | some rightPath =>
                    rw [right] at foundPath
                    simp only [Option.some.injEq] at foundPath
                    subst foundPath
                    have headNotLater : head.index ∉ rightPath.map Prod.fst :=
                      (List.nodup_cons.mp nodup).1
                    have headNotTaken : head.index ∉ (rightPath.take tail.length).map Prod.fst :=
                      fun member => headNotLater
                        (List.mem_of_mem_take (by simpa [List.map_take] using member))
                    have takeEq : ((head.index, true) :: rightPath).take (head :: tail).length =
                        (head.index, true) :: rightPath.take tail.length := by
                      rw [List.length_cons, List.take_succ_cons]
                    rw [takeEq, updateAll_cons]
                    apply Term.falsifiedBy_cons_of_fixed
                    rw [updateAll_of_not_mem (Function.update path head.index (some true))
                      (rightPath.take tail.length) head.index headNotTaken, Function.update_self]
                    have falseValue : head.value = false := by
                      cases valueEq : head.value <;> simp_all
                    rw [falseValue]
                    rfl
                | none => simp [right] at foundPath

end DecisionTree

end DeltaCircuit.BooleanComplexity
