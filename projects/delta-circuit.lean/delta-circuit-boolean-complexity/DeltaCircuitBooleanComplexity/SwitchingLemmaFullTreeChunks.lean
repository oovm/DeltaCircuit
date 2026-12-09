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

end DecisionTree

end DeltaCircuit.BooleanComplexity
