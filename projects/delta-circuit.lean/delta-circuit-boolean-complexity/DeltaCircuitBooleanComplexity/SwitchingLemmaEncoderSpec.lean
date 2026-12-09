/-
# Switching Lemma：编码器与解码器的结构规格

本文件给出逐块编码与解码的精确规格：

* `encodeChunk` 把自由文字与路径条目按位配对，建议数为配对数；
* 解码器沿同一顺序恢复路径变量，剩余建议原样返回；
* 编码器只在被消耗的路径变量上更新满足值函数。

这些规格是编码器与解码器互逆（roundtrip）的直接基础。
-/
import DeltaCircuitBooleanComplexity.SwitchingLemmaEncoder

namespace DeltaCircuit.BooleanComplexity

/-- 路径变量集合在首条目上的展开。 -/
theorem mem_pathVariables_cons (entry : Fin inputCount × Bool)
    (rest : List (Fin inputCount × Bool)) (index : Fin inputCount) :
    index ∈ RandomRestriction.pathVariables (entry :: rest) ↔
      index = entry.1 ∨ index ∈ RandomRestriction.pathVariables rest := by
  simp [RandomRestriction.pathVariables, List.map_cons, eq_comm]

namespace DecisionTree

variable {inputCount : Nat}

/-- 逐段赋值的复合。 -/
theorem updateAll_append (path : Fin inputCount → Option Bool)
    (first second : List (Fin inputCount × Bool)) :
    updateAll path (first ++ second) = updateAll (updateAll path first) second := by
  induction first generalizing path with
  | nil => rfl
  | cons entry rest inductionHypothesis =>
      rw [List.cons_append, updateAll_cons, updateAll_cons, inductionHypothesis]

/-- 在路径外一致的两个赋值，逐段更新后仍一致。 -/
theorem updateAll_eq_of_agree (first second : Fin inputCount → Option Bool)
    (path : List (Fin inputCount × Bool))
    (agree : ∀ index, index ∉ RandomRestriction.pathVariables path →
      first index = second index) :
    updateAll first path = updateAll second path := by
  induction path generalizing first second with
  | nil =>
      funext index
      exact agree index (by simp [RandomRestriction.pathVariables])
  | cons entry rest inductionHypothesis =>
      rw [updateAll_cons, updateAll_cons]
      apply inductionHypothesis
      intro index absent
      by_cases same : index = entry.1
      · rw [same, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne same, Function.update_of_ne same]
        apply agree
        intro member
        apply absent
        rcases (mem_pathVariables_cons entry rest index).mp member with sameIndex | later
        · exact absurd sameIndex same
        · exact later

end DecisionTree

/-- 编码链的展开式（首对非空时）。 -/
theorem encodeChunk_cons (freeHead : Literal inputCount × Nat)
    (freeRest : List (Literal inputCount × Nat))
    (entry : Fin inputCount × Bool) (entryRest : List (Fin inputCount × Bool))
    (gamma : Fin inputCount → Bool) :
    encodeChunk (freeHead :: freeRest) (entry :: entryRest) gamma =
      (let gamma' := Function.update gamma freeHead.1.index freeHead.1.value
       let result := encodeChunk freeRest entryRest gamma'
       (⟨freeHead.2, entry.2, freeRest.isEmpty⟩ :: result.1, result.2.1,
         (freeHead.1.index, entry.2) :: result.2.2)) := rfl

/-- 编码一条链产生的建议数等于配对数。 -/
theorem encodeChunk_advice_length (free : List (Literal inputCount × Nat))
    (entries : List (Fin inputCount × Bool)) (gamma : Fin inputCount → Bool) :
    (encodeChunk free entries gamma).1.length = min free.length entries.length := by
  induction free generalizing entries gamma with
  | nil => cases entries <;> rfl
  | cons head freeRest inductionHypothesis =>
      obtain ⟨literal, position⟩ := head
      cases entries with
      | nil => rfl
      | cons entry entryRest =>
          rw [encodeChunk_cons]
          dsimp only
          simp only [List.length_cons]
          rw [inductionHypothesis]
          omega

/-- 编码一条链消耗的路径条目数等于配对数。 -/
theorem encodeChunk_consumed_length (free : List (Literal inputCount × Nat))
    (entries : List (Fin inputCount × Bool)) (gamma : Fin inputCount → Bool) :
    (encodeChunk free entries gamma).2.2.length = min free.length entries.length := by
  induction free generalizing entries gamma with
  | nil => cases entries <;> rfl
  | cons head freeRest inductionHypothesis =>
      obtain ⟨literal, position⟩ := head
      cases entries with
      | nil => rfl
      | cons entry entryRest =>
          rw [encodeChunk_cons]
          dsimp only
          simp only [List.length_cons]
          rw [inductionHypothesis]
          omega

/-- 编码一条链消耗的变量恰是被配对自由文字的变量。 -/
theorem encodeChunk_consumed_vars (free : List (Literal inputCount × Nat))
    (entries : List (Fin inputCount × Bool)) (gamma : Fin inputCount → Bool) :
    (encodeChunk free entries gamma).2.2.map Prod.fst =
      (free.take (min free.length entries.length)).map (fun entry => entry.1.index) := by
  induction free generalizing entries gamma with
  | nil => cases entries <;> simp [encodeChunk]
  | cons head freeRest inductionHypothesis =>
      obtain ⟨literal, position⟩ := head
      cases entries with
      | nil => simp [encodeChunk]
      | cons entry entryRest =>
          rw [encodeChunk_cons]
          dsimp only
          simp only [List.map_cons, List.length_cons]
          rw [inductionHypothesis]
          rw [Nat.succ_min_succ, List.take_succ_cons, List.map_cons]

/-- 逐位配对规格：建议与消耗条目都由自由文字和路径条目给出。 -/
theorem encodeChunk_spec (free : List (Literal inputCount × Nat))
    (entries : List (Fin inputCount × Bool)) (gamma : Fin inputCount → Bool) :
    ∀ j, j < min free.length entries.length →
      ∃ (literal : Literal inputCount) (position : Nat) (entry : Fin inputCount × Bool),
        free[j]? = some (literal, position) ∧
        entries[j]? = some entry ∧
        (encodeChunk free entries gamma).1[j]? =
          some ⟨position, entry.2, (free.drop (j + 1)).isEmpty⟩ ∧
        (encodeChunk free entries gamma).2.2[j]? = some (literal.index, entry.2) := by
  induction free generalizing entries gamma with
  | nil => intro j impossible; simp at impossible
  | cons head freeRest inductionHypothesis =>
      obtain ⟨headLiteral, headPosition⟩ := head
      cases entries with
      | nil => intro j impossible; simp at impossible
      | cons entry entryRest =>
          intro j bound
          rw [encodeChunk_cons]
          dsimp only
          cases j with
          | zero =>
              exact ⟨headLiteral, headPosition, entry, rfl, rfl, rfl, rfl⟩
          | succ j =>
              obtain ⟨literal, position, restEntry, freeEq, entryEq, adviceEq, consumedEq⟩ :=
                inductionHypothesis entryRest
                  (Function.update gamma headLiteral.index headLiteral.value) j (by
                    simp only [List.length_cons] at bound ⊢
                    omega)
              refine ⟨literal, position, restEntry, ?_, ?_, adviceEq, consumedEq⟩
              · simpa using freeEq
              · simpa using entryEq

/-- 编码器只在被消耗的变量上更新满足值函数。 -/
theorem encodeChunk_gamma_of_not_mem_consumed (free : List (Literal inputCount × Nat))
    (entries : List (Fin inputCount × Bool)) (gamma : Fin inputCount → Bool)
    (index : Fin inputCount)
    (absent : index ∉ (encodeChunk free entries gamma).2.2.map Prod.fst) :
    (encodeChunk free entries gamma).2.1 index = gamma index := by
  induction free generalizing entries gamma with
  | nil => cases entries <;> rfl
  | cons head freeRest inductionHypothesis =>
      obtain ⟨literal, position⟩ := head
      cases entries with
      | nil => rfl
      | cons entry entryRest =>
          rw [encodeChunk_cons] at absent ⊢
          dsimp only at absent ⊢
          have different : literal.index ≠ index := by
            intro same
            apply absent
            rw [List.map_cons, ← same]
            exact List.mem_cons_self ..
          have restAbsent : index ∉ (encodeChunk freeRest entryRest
              (Function.update gamma literal.index literal.value)).2.2.map Prod.fst := by
            intro member
            apply absent
            rw [List.map_cons]
            exact List.mem_cons_of_mem _ member
          rw [inductionHypothesis entryRest
            (Function.update gamma literal.index literal.value) restAbsent]
          exact Function.update_of_ne different.symm ..

/-- 自由文字变量互不相同时，编码后满足值函数在配对上取文字值。 -/
theorem encodeChunk_gamma_spec (free : List (Literal inputCount × Nat))
    (entries : List (Fin inputCount × Bool)) (gamma : Fin inputCount → Bool)
    (nodup : (free.map (fun entry => entry.1.index)).Nodup) :
    ∀ j, j < min free.length entries.length → ∀ (literal : Literal inputCount) (position : Nat),
      free[j]? = some (literal, position) →
        (encodeChunk free entries gamma).2.1 literal.index = literal.value := by
  induction free generalizing entries gamma with
  | nil => intro j impossible; simp at impossible
  | cons head freeRest inductionHypothesis =>
      obtain ⟨headLiteral, headPosition⟩ := head
      have headNotMem : headLiteral.index ∉ freeRest.map (fun entry => entry.1.index) :=
        (List.nodup_cons.mp nodup).1
      have restNodup : (freeRest.map (fun entry => entry.1.index)).Nodup :=
        (List.nodup_cons.mp nodup).2
      cases entries with
      | nil => intro j impossible; simp at impossible
      | cons entry entryRest =>
          intro j bound literal position freeEq
          rw [encodeChunk_cons]
          dsimp only
          cases j with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at freeEq
              obtain ⟨sameLiteral, _⟩ := freeEq
              subst sameLiteral
              have absent : headLiteral.index ∉ (encodeChunk freeRest entryRest
                  (Function.update gamma headLiteral.index headLiteral.value)).2.2.map Prod.fst := by
                intro member
                rw [encodeChunk_consumed_vars] at member
                rw [List.mem_map] at member
                obtain ⟨laterPair, laterMember, laterIndex⟩ := member
                apply headNotMem
                rw [List.mem_map]
                refine ⟨laterPair, List.mem_of_mem_take laterMember, ?_⟩
                exact laterIndex
              rw [encodeChunk_gamma_of_not_mem_consumed freeRest entryRest
                (Function.update gamma headLiteral.index headLiteral.value)
                headLiteral.index absent]
              exact Function.update_self ..
          | succ j =>
              exact inductionHypothesis entryRest
                (Function.update gamma headLiteral.index headLiteral.value) restNodup j
                (by simp only [List.length_cons] at bound ⊢; omega) literal position
                (by simpa using freeEq)

/-- 不在路径上的变量在像赋值下保持原限制的值。 -/
theorem imageFunction_of_not_mem (restriction : Fin inputCount → Option Bool)
    (path : List (Fin inputCount × Bool)) (gamma : Fin inputCount → Bool)
    (index : Fin inputCount) (absent : index ∉ path.map Prod.fst) :
    imageFunction restriction path gamma index = restriction index := by
  simp only [imageFunction, RandomRestriction.pathVariables, List.mem_toFinset, absent,
    if_false]

/-- 路径变量在像赋值下取 `gamma` 值。 -/
theorem imageFunction_of_mem (restriction : Fin inputCount → Option Bool)
    (path : List (Fin inputCount × Bool)) (gamma : Fin inputCount → Bool)
    (index : Fin inputCount) (member : index ∈ path.map Prod.fst) :
    imageFunction restriction path gamma index = some (gamma index) := by
  simp only [imageFunction, RandomRestriction.pathVariables, List.mem_toFinset, member,
    if_true]

/-- 像赋值沿路径前段推进，等于“余下路径的像赋值”。 -/
theorem updateAll_imageFunction (restriction : Fin inputCount → Option Bool)
    (path : List (Fin inputCount × Bool)) (gamma : Fin inputCount → Bool) (k : Nat)
    (nodup : (path.map Prod.fst).Nodup) :
    DecisionTree.updateAll (imageFunction restriction path gamma) (path.take k) =
      imageFunction (DecisionTree.updateAll restriction (path.take k)) (path.drop k) gamma := by
  have combined : (path.take k).map Prod.fst ++ (path.drop k).map Prod.fst =
      path.map Prod.fst := by
    rw [← List.map_append, List.take_append_drop]
  have parts := List.nodup_append'.mp (by rw [combined]; exact nodup)
  have nodupTake : ((path.take k).map Prod.fst).Nodup := parts.1
  have disjoint : ∀ index, index ∈ (path.take k).map Prod.fst →
      index ∉ (path.drop k).map Prod.fst := parts.2.2
  funext index
  by_cases inTake : index ∈ (path.take k).map Prod.fst
  · obtain ⟨entry, entryMember, entryIndex⟩ := List.mem_map.mp inTake
    have pairMember : (index, entry.2) ∈ path.take k := by
      have equal : (index, entry.2) = entry := by
        rw [← entryIndex]
      rw [equal]
      exact entryMember
    rw [DecisionTree.updateAll_of_mem (imageFunction restriction path gamma) (path.take k)
      index entry.2 nodupTake pairMember,
      imageFunction_of_not_mem (DecisionTree.updateAll restriction (path.take k))
        (path.drop k) gamma index (disjoint index inTake),
      DecisionTree.updateAll_of_mem restriction (path.take k) index entry.2 nodupTake pairMember]
  · rw [DecisionTree.updateAll_of_not_mem (imageFunction restriction path gamma)
      (path.take k) index inTake]
    by_cases inDrop : index ∈ (path.drop k).map Prod.fst
    · have inPathVars : index ∈ path.map Prod.fst := by
        have dropped : index ∈ (path.map Prod.fst).drop k := by
          rwa [← List.map_drop]
        exact List.mem_of_mem_drop dropped
      rw [imageFunction_of_mem restriction path gamma index inPathVars,
        imageFunction_of_mem (DecisionTree.updateAll restriction (path.take k))
          (path.drop k) gamma index inDrop]
    · have notInPath : index ∉ path.map Prod.fst := by
        intro member
        rw [← combined] at member
        rcases List.mem_append.mp member with earlier | later
        · exact inTake earlier
        · exact inDrop later
      rw [imageFunction_of_not_mem restriction path gamma index notInPath,
        imageFunction_of_not_mem (DecisionTree.updateAll restriction (path.take k))
          (path.drop k) gamma index inDrop,
        DecisionTree.updateAll_of_not_mem restriction (path.take k) index inTake]

/-- 在逐位对应且路径条目已截断时，消耗列表恰为路径前缀。 -/
theorem encodeChunk_consumed_eq_take (free : List (Literal inputCount × Nat))
    (entries path : List (Fin inputCount × Bool)) (gamma : Fin inputCount → Bool)
    (k : Nat) (entriesEq : entries = path.take k) (entriesLength : entries.length = k)
    (kBound : k ≤ free.length)
    (correspond : ∀ j, j < k → ∀ (literal : Literal inputCount) (position : Nat),
      free[j]? = some (literal, position) → ∃ value, path[j]? = some (literal.index, value)) :
    (encodeChunk free entries gamma).2.2 = path.take k := by
  subst entries
  have pairLength : min free.length (path.take k).length = k := by
    rw [entriesLength]
    omega
  apply List.ext_getElem?
  intro n
  by_cases small : n < k
  · obtain ⟨literal, position, entry, freeEq, entryEq, _, consumedEq⟩ :=
      encodeChunk_spec free (path.take k) gamma n (by rw [pairLength]; exact small)
    obtain ⟨value, pathEq⟩ := correspond n small literal position freeEq
    have entriesIndex : (path.take k)[n]? = path[n]? := List.getElem?_take_of_lt small
    have sameEntry : entry = (literal.index, value) := by
      have equality : some entry = some (literal.index, value) := by
        rw [← entryEq, entriesIndex, pathEq]
      exact Option.some.inj equality
    rw [consumedEq, List.getElem?_take_of_lt small, pathEq, sameEntry]
  · have consumedNone : (encodeChunk free (path.take k) gamma).2.2[n]? = none := by
      rw [List.getElem?_eq_none_iff]
      rw [encodeChunk_consumed_length, pairLength]
      omega
    have takenNone : (path.take k)[n]? = none := by
      rw [List.getElem?_eq_none_iff, List.length_take]
      omega
    rw [consumedNone, takenNone]

/-- 解码器逐块恢复编码建议：剩余建议原样返回。 -/
theorem decodeChunk_encodeChunk (term : Term inputCount) :
    ∀ (free : List (Literal inputCount × Nat))
      (entries : List (Fin inputCount × Bool)) (gamma : Fin inputCount → Bool)
      (assignment : Fin inputCount → Option Bool) (tail : List (SwitchingAdvice inputCount))
      (lookup : ∀ (literal : Literal inputCount) (position : Nat),
        (literal, position) ∈ free → term[position]? = some literal)
      (nonempty : free ≠ [])
      (complete : free.length ≤ entries.length ∨ tail = []),
      ∃ (recovered : List (Fin inputCount)) (final : Fin inputCount → Option Bool),
        decodeChunk term assignment ((encodeChunk free entries gamma).1 ++ tail) =
          some (recovered, final, tail) ∧
        recovered = (free.take (min free.length entries.length)).map
          (fun entry => entry.1.index) ∧
        final = DecisionTree.updateAll assignment (encodeChunk free entries gamma).2.2 := by
  intro free
  induction free with
  | nil => intro entries gamma assignment tail lookup nonempty complete
           exact absurd rfl nonempty
  | cons head freeRest inductionHypothesis =>
      intro entries gamma assignment tail lookup nonempty complete
      obtain ⟨literal, position⟩ := head
      cases entries with
      | nil =>
          have empty : tail = [] := by
            rcases complete with enough | empty
            · simp at enough
            · exact empty
          subst empty
          refine ⟨[], assignment, ?_, ?_, ?_⟩
          · show decodeChunk term assignment [] = some ([], assignment, [])
            rfl
          · simp
          · show assignment = DecisionTree.updateAll assignment []
            rw [DecisionTree.updateAll_nil]
      | cons entry entryRest =>
          have positionLookup : term[position]? = some literal :=
            lookup literal position (List.mem_cons_self ..)
          rw [encodeChunk_cons]
          dsimp only
          cases lastFlag : freeRest.isEmpty with
          | true =>
              have freeEmpty : freeRest = [] := List.isEmpty_iff.mp lastFlag
              subst freeRest
              refine ⟨[literal.index], Function.update assignment literal.index (some entry.2),
                ?_, ?_, ?_⟩
              · show decodeChunk term assignment
                  ((⟨position, entry.2, true⟩ ::
                    (encodeChunk [] entryRest
                      (Function.update gamma literal.index literal.value)).1) ++ tail) =
                  some ([literal.index],
                    Function.update assignment literal.index (some entry.2), tail)
                rw [show encodeChunk [] entryRest
                    (Function.update gamma literal.index literal.value) =
                    ([], Function.update gamma literal.index literal.value, []) from rfl]
                dsimp only
                rw [List.cons_append, List.nil_append, decodeChunk.eq_2, positionLookup]
                rfl
              · simp
              · show Function.update assignment literal.index (some entry.2) =
                  DecisionTree.updateAll assignment [(literal.index, entry.2)]
                rw [DecisionTree.updateAll_cons, DecisionTree.updateAll_nil]
          | false =>
              have freeNonempty : freeRest ≠ [] := by
                intro empty
                rw [empty] at lastFlag
                simp at lastFlag
              have completeRest : freeRest.length ≤ entryRest.length ∨ tail = [] := by
                rcases complete with enough | empty
                · left
                  simp only [List.length_cons] at enough
                  omega
                · right
                  exact empty
              obtain ⟨recovered, final, decodeEq, recoveredEq, finalEq⟩ :=
                inductionHypothesis entryRest
                  (Function.update gamma literal.index literal.value)
                  (Function.update assignment literal.index (some entry.2)) tail
                  (fun other otherPosition member =>
                    lookup other otherPosition (List.mem_cons_of_mem _ member))
                  freeNonempty completeRest
              refine ⟨literal.index :: recovered, final, ?_, ?_, ?_⟩
              · show decodeChunk term assignment
                  ((⟨position, entry.2, false⟩ ::
                    (encodeChunk freeRest entryRest
                      (Function.update gamma literal.index literal.value)).1) ++ tail) =
                  some (literal.index :: recovered, final, tail)
                rw [List.cons_append, decodeChunk.eq_2, positionLookup]
                simp only [Bool.false_eq_true, if_false]
                rw [decodeEq]
              · rw [recoveredEq]
                show literal.index :: List.map (fun entry : Literal inputCount × Nat => entry.1.index)
                    (List.take (min freeRest.length entryRest.length) freeRest) =
                  List.map (fun entry : Literal inputCount × Nat => entry.1.index)
                    (List.take (min (Nat.succ freeRest.length) (Nat.succ entryRest.length))
                      ((literal, position) :: freeRest))
                rw [Nat.succ_min_succ, List.take_succ_cons, List.map_cons]
              · rw [finalEq]
                rfl

end DeltaCircuit.BooleanComplexity
