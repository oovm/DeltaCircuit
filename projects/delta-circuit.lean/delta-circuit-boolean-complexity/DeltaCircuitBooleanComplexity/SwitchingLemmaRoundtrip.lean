/-
# Switching Lemma：编码器与解码器互逆（roundtrip）

本文件是整个计数论证的核心：坏限制沿规范树路径被编码为
“像限制 + 建议序列”，解码器从像限制与建议序列恢复原限制。

证明按编码燃料归纳。每一轮：

* 编码器取当前首个未否证项的自由文字，与路径条目按位配对；
* 块分解给出路径在该块上的取值，并给出后续 DNF 的树；
* 像赋值下首活项与原限制一致，解码器按建议恢复块内变量；
* 归纳假设处理余下路径，像赋值经 `updateAll_imageFunction` 与递推状态衔接。

结论同时给出建议长度、消耗路径、满足值稳定性与恢复出的限制。
-/
import DeltaCircuitBooleanComplexity.SwitchingLemmaDecoderAlignment
import DeltaCircuitBooleanComplexity.SwitchingLemmaComposition

namespace DeltaCircuit.BooleanComplexity

open DecisionTree

namespace Term

variable {inputCount : Nat}

/-- 项中每个自由文字都在自由文字表中出现。 -/
theorem exists_freeWithPositions_of_mem (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) :
    ∀ {literal : Literal inputCount}, literal ∈ term →
      restriction literal.index = none →
      ∃ position, (literal, position) ∈ freeWithPositions restriction term := by
  induction term with
  | nil => intro literal member; simp at member
  | cons head rest inductionHypothesis =>
      intro literal member free
      rw [freeWithPositions_cons]
      rcases List.mem_cons.mp member with same | later
      · subst same
        refine ⟨0, ?_⟩
        rw [if_pos free]
        exact List.mem_append_left _ (by simp)
      · obtain ⟨position, found⟩ := inductionHypothesis later free
        refine ⟨position + 1, ?_⟩
        apply List.mem_append_right
        rw [List.mem_map]
        exact ⟨(literal, position), found, rfl⟩

/-- 映射后的文字成员可还原出原始位置。 -/
theorem exists_mem_of_mem_map {restriction : Fin inputCount → Option Bool}
    {term : Term inputCount} {literal : Literal inputCount}
    (member : literal ∈ (freeWithPositions restriction term).map Prod.fst) :
    ∃ position, (literal, position) ∈ freeWithPositions restriction term := by
  obtain ⟨entry, entryMember, entryValue⟩ := List.mem_map.mp member
  refine ⟨entry.2, ?_⟩
  rw [← entryValue]
  exact entryMember

end Term

namespace DecisionTree

variable {inputCount : Nat}

/-- 两个只在块外有差异的赋值，逐段更新在块变量上一致。 -/
theorem updateAll_eq_of_free_pair (first second : Fin inputCount → Option Bool)
    (chunk : List (Fin inputCount × Bool))
    (firstFree : ∀ entry ∈ chunk, first entry.1 = none)
    (secondFree : ∀ entry ∈ chunk, second entry.1 = none)
    (nodupChunk : (chunk.map Prod.fst).Nodup) :
    ∀ index, index ∈ chunk.map Prod.fst →
      updateAll first chunk index = updateAll second chunk index := by
  induction chunk generalizing first second with
  | nil => intro index member; simp at member
  | cons head tail inductionHypothesis =>
      intro index member
      have headNotTail : head.1 ∉ tail.map Prod.fst := (List.nodup_cons.mp nodupChunk).1
      have tailNodup : (tail.map Prod.fst).Nodup := (List.nodup_cons.mp nodupChunk).2
      by_cases sameHead : index = head.1
      · rw [sameHead, updateAll_cons_of_not_mem first head tail headNotTail,
          updateAll_cons_of_not_mem second head tail headNotTail]
      · rw [updateAll_cons, updateAll_cons]
        have tailMember : index ∈ tail.map Prod.fst := by
          rcases List.mem_cons.mp member with same | later
          · exact absurd same sameHead
          · exact later
        have firstTail : ∀ entry ∈ tail,
            Function.update first head.1 (some head.2) entry.1 = none := by
          intro entry entryMember
          have different : entry.1 ≠ head.1 := by
            intro equal
            exact headNotTail (equal ▸ List.mem_map.mpr ⟨entry, entryMember, rfl⟩)
          rw [Function.update_of_ne different]
          exact firstFree entry (List.mem_cons_of_mem _ entryMember)
        have secondTail : ∀ entry ∈ tail,
            Function.update second head.1 (some head.2) entry.1 = none := by
          intro entry entryMember
          have different : entry.1 ≠ head.1 := by
            intro equal
            exact headNotTail (equal ▸ List.mem_map.mpr ⟨entry, entryMember, rfl⟩)
          rw [Function.update_of_ne different]
          exact secondFree entry (List.mem_cons_of_mem _ entryMember)
        exact inductionHypothesis (Function.update first head.1 (some head.2))
          (Function.update second head.1 (some head.2)) firstTail secondTail tailNodup
          index tailMember

/-- `updateAll` 在只含自由变量的块上与原限制无关。 -/
theorem updateAll_eq_none_of_free (restriction : Fin inputCount → Option Bool)
    (chunk : List (Fin inputCount × Bool))
    (freeOnChunk : ∀ entry ∈ chunk, restriction entry.1 = none)
    (nodupChunk : (chunk.map Prod.fst).Nodup) :
    ∀ index, index ∈ chunk.map Prod.fst →
      updateAll restriction chunk index = updateAll (fun _ => none) chunk index :=
  updateAll_eq_of_free_pair restriction (fun _ => none) chunk freeOnChunk
    (fun entry _ => rfl) nodupChunk

/-- `updateAll` 只在块变量上产生固定值。 -/
theorem mem_of_updateAll_none_some (chunk : List (Fin inputCount × Bool))
    (index : Fin inputCount) (value : Bool)
    (found : updateAll (fun _ => none) chunk index = some value) :
    index ∈ chunk.map Prod.fst := by
  by_contra absent
  rw [updateAll_of_not_mem (fun _ => none) chunk index absent] at found
  simp at found

/-- 块内取值否证受限项时，原限制加强后否证原项。 -/
theorem falsifiedBy_of_chunk_values (restriction : Fin inputCount → Option Bool)
    (chunk : List (Fin inputCount × Bool)) (term : Term inputCount)
    (freeOnChunk : ∀ entry ∈ chunk, restriction entry.1 = none)
    (nodupChunk : (chunk.map Prod.fst).Nodup)
    (falsified : Term.FalsifiedBy (updateAll (fun _ => none) chunk)
      ((Term.freeWithPositions restriction term).map Prod.fst)) :
    Term.FalsifiedBy (updateAll restriction chunk) term := by
  simp only [Term.FalsifiedBy, Term.falsifiedBy_eq_true_iff] at falsified ⊢
  obtain ⟨literal, member, fixed⟩ := falsified
  obtain ⟨position, freeMember⟩ := Term.exists_mem_of_mem_map member
  refine ⟨literal, List.mem_of_getElem? (Term.mem_freeWithPositions restriction term freeMember).1, ?_⟩
  have inChunk : literal.index ∈ chunk.map Prod.fst :=
    mem_of_updateAll_none_some chunk literal.index (!literal.value) fixed
  rw [updateAll_eq_none_of_free restriction chunk freeOnChunk nodupChunk literal.index inChunk]
  exact fixed

end DecisionTree

namespace Dnf

variable {inputCount : Nat}

/-- 受限 DNF 首项非空时，首活项存在。 -/
theorem firstLive_some_of_restrictAt_cons (restriction : Fin inputCount → Option Bool)
    (dnf : Dnf inputCount) (first : Term inputCount) (rest : Dnf inputCount)
    (nonempty : first ≠ [])
    (shape : restrictAt restriction dnf = first :: rest) :
    ∃ term, firstLive restriction dnf = some term := by
  cases found : firstLive restriction dnf with
  | none =>
      exfalso
      have empty : restrictAt restriction dnf = [] :=
        (restrictAt_eq_nil_iff restriction dnf).mpr found
      rw [empty] at shape
      simp at shape
  | some term => exact ⟨term, rfl⟩

end Dnf

/-- 块内自由文字的路径变量取文字满足值。 -/
theorem gamma_of_path_mem (free : List (Literal inputCount × Nat))
    (path : List (Fin inputCount × Bool))
    (gammaChunk gammaFinal : Fin inputCount → Bool) (range : Nat)
    (rangeEq : range = min free.length path.length)
    (nodupFree : (free.map (fun entry => entry.1.index)).Nodup)
    (nodupPath : (path.map Prod.fst).Nodup)
    (covers : ∀ j, j < range →
      ∃ (literal : Literal inputCount) (position : Nat) (value : Bool),
        free[j]? = some (literal, position) ∧
        path[j]? = some (literal.index, value))
    (stable : ∀ index, index ∉ (path.drop range).map Prod.fst →
      gammaFinal index = gammaChunk index)
    (gammaSpec : ∀ j, j < range → ∀ (literal : Literal inputCount) (position : Nat),
      free[j]? = some (literal, position) →
        gammaChunk literal.index = literal.value)
    {literal : Literal inputCount} {position : Nat}
    (freeMember : (literal, position) ∈ free)
    (inPath : literal.index ∈ path.map Prod.fst) :
    gammaFinal literal.index = literal.value := by
  obtain ⟨j, jEq⟩ := List.mem_iff_getElem?.mp freeMember
  obtain ⟨i, value, iEq⟩ : ∃ i, ∃ value : Bool, path[i]? = some (literal.index, value) := by
    obtain ⟨i, iMap⟩ := List.mem_iff_getElem?.mp inPath
    refine ⟨i, ?_⟩
    rw [List.getElem?_map] at iMap
    cases h : path[i]? with
    | none => rw [h] at iMap; simp at iMap
    | some entry =>
        rw [h] at iMap
        simp only [Option.map_some, Option.some.injEq] at iMap
        exact ⟨entry.2, by
          rw [h, show entry = (entry.1, entry.2) from Prod.mk.eta.symm, iMap]⟩
  have jLength : j < free.length := (List.getElem?_eq_some_iff.mp jEq).1
  have iLength : i < path.length := (List.getElem?_eq_some_iff.mp iEq).1
  have jSmall : j < range := by
    by_contra notSmall
    have rangeLe : range ≤ j := by omega
    have rangeLt : range < free.length := by omega
    have rangePath : range = path.length := by
      rw [rangeEq] at rangeLt ⊢
      omega
    have iSmall : i < range := by rw [rangePath]; exact iLength
    obtain ⟨coveredLiteral, coveredPosition, coveredValue, coveredFree, coveredPath⟩ := covers i iSmall
    have coveredIndex : coveredLiteral.index = literal.index := by
      have equality : some (coveredLiteral.index, coveredValue) = some (literal.index, value) := by
        rw [← coveredPath, iEq]
      exact (Prod.mk.inj (Option.some.inj equality)).1
    have jMapped : (free.map (fun entry => entry.1.index))[j]? = some literal.index := by
      rw [List.getElem?_map, jEq]
      rfl
    have iMapped : (free.map (fun entry => entry.1.index))[i]? = some literal.index := by
      rw [List.getElem?_map]
      cases h : free[i]? with
      | none => rw [h] at coveredFree; simp at coveredFree
      | some pair =>
          rw [h] at coveredFree
          simp only [Option.map_some, Option.some.injEq] at coveredFree
          have pairIndex : pair.1.index = literal.index := by
            rw [coveredFree]
            exact coveredIndex
          show Option.map (fun entry : Literal inputCount × Nat => entry.1.index) (some pair) =
            some literal.index
          rw [Option.map_some, pairIndex]
    have mappedLength : j < (free.map (fun entry => entry.1.index)).length := by
      rw [List.length_map]
      exact jLength
    have positions : j = i :=
      (List.Nodup.getElem?_inj mappedLength nodupFree).mp (by rw [jMapped, iMapped])
    omega
  have notInDrop : literal.index ∉ (path.drop range).map Prod.fst := by
    intro member
    obtain ⟨i', i'Map⟩ := List.mem_iff_getElem?.mp member
    rw [List.getElem?_map] at i'Map
    cases h : (path.drop range)[i']? with
    | none => rw [h] at i'Map; simp at i'Map
    | some entry =>
        rw [h] at i'Map
        simp only [Option.map_some, Option.some.injEq] at i'Map
        have pathEq : path[range + i']? = some entry := by
          rw [← List.getElem?_drop]
          exact h
        have entryIndex : entry.1 = literal.index := i'Map
        obtain ⟨coveredLiteral, coveredPosition, coveredValue, coveredFree, coveredPath⟩ :=
          covers j jSmall
        have coveredLiteralEq : coveredLiteral = literal := by
          have equality : some (coveredLiteral, coveredPosition) = some (literal, position) := by
            rw [← coveredFree, jEq]
          exact (Prod.mk.inj (Option.some.inj equality)).1
        have pathJ : path[j]? = some (literal.index, coveredValue) := by
          rw [← coveredLiteralEq]
          exact coveredPath
        have mappedJ : (path.map Prod.fst)[j]? = some literal.index := by
          rw [List.getElem?_map, pathJ]
          rfl
        have mappedI : (path.map Prod.fst)[range + i']? = some literal.index := by
          rw [List.getElem?_map, pathEq]
          show Option.map Prod.fst (some entry) = some literal.index
          rw [Option.map_some, entryIndex]
        have jLen : j < (path.map Prod.fst).length := by
          rw [List.length_map]
          exact (List.getElem?_eq_some_iff.mp pathJ).1
        have positions : j = range + i' :=
          (List.Nodup.getElem?_inj jLen nodupPath).mp (by rw [mappedJ, mappedI])
        omega
  rw [stable literal.index notInDrop]
  exact gammaSpec j jSmall literal position jEq

/-- 空路径的编码与解码。 -/
theorem decode_encode_empty (fuel : Nat) (F : Nat) (dfuel : Nat) (dnf : Dnf inputCount)
    (restriction : Fin inputCount → Option Bool) (gamma : Fin inputCount → Bool) :
    ∃ (advice : List (SwitchingAdvice inputCount)) (gammaFinal : Fin inputCount → Bool)
      (consumed : List (Fin inputCount × Bool)) (recovered : List (Fin inputCount))
      (final : Fin inputCount → Option Bool),
      encodeFromAux fuel dnf restriction gamma [] = (advice, gammaFinal, consumed) ∧
      advice.length = 0 ∧
      consumed = [] ∧
      (∀ index, index ∉ ([] : List (Fin inputCount × Bool)).map Prod.fst →
        gammaFinal index = gamma index) ∧
      decodeFromAux dfuel dnf (imageFunction restriction [] gammaFinal) advice =
        some (recovered, final) ∧
      recovered.toFinset = RandomRestriction.pathVariables ([] : List (Fin inputCount × Bool)) ∧
      final = DecisionTree.updateAll restriction [] := by
  have imageNil : imageFunction restriction ([] : List (Fin inputCount × Bool)) gamma = restriction := by
    funext index
    exact imageFunction_of_not_mem restriction [] gamma index
      (by simp [RandomRestriction.pathVariables])
  refine ⟨[], gamma, [], [], imageFunction restriction [] gamma, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · cases fuel with
    | zero => rfl
    | succ fuel => exact encodeFromAux.eq_2 ..
  · intro index absent
    rfl
  · cases dfuel with
    | zero => exact decodeFromAux.eq_1 ..
    | succ dfuel => exact decodeFromAux.eq_3 ..
  · rfl
  · rw [DecisionTree.updateAll_nil]
    exact imageNil

/-- 编码燃料归纳：编码器与解码器沿同一条路径互逆。 -/
theorem decode_encode_aux (efuel : Nat) :
    ∀ (F : Nat) (dnf : Dnf inputCount) (restriction : Fin inputCount → Option Bool)
      (gamma : Fin inputCount → Bool) (path : List (Fin inputCount × Bool)) (dfuel : Nat),
      Dnf.TermsNodup dnf →
      path.length ≤ efuel →
      path.length ≤ dfuel →
      (∀ entry ∈ path, restriction entry.1 = none) →
      (path.map Prod.fst).Nodup →
      findPath path.length (fullTreeAux F (Dnf.restrictAt restriction dnf)) = some path →
      ∃ (advice : List (SwitchingAdvice inputCount)) (gammaFinal : Fin inputCount → Bool)
        (consumed : List (Fin inputCount × Bool)) (recovered : List (Fin inputCount))
        (final : Fin inputCount → Option Bool),
        encodeFromAux efuel dnf restriction gamma path = (advice, gammaFinal, consumed) ∧
        advice.length = path.length ∧
        consumed = path ∧
        (∀ index, index ∉ path.map Prod.fst → gammaFinal index = gamma index) ∧
        decodeFromAux dfuel dnf (imageFunction restriction path gammaFinal) advice =
          some (recovered, final) ∧
        recovered.toFinset = RandomRestriction.pathVariables path ∧
        final = DecisionTree.updateAll restriction path := by
  induction efuel with
  | zero =>
      intro F dnf restriction gamma path dfuel nodupTerms lenFuel lenDecoder freeVars
        nodupPath foundPath
      have empty : path = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst empty
      exact decode_encode_empty 0 F dfuel dnf restriction gamma
  | succ efuel ih =>
      intro F dnf restriction gamma path dfuel nodupTerms lenFuel lenDecoder freeVars
        nodupPath foundPath
      cases path with
      | nil => exact decode_encode_empty (efuel + 1) F dfuel dnf restriction gamma
      | cons entry entries =>
          cases dfuel with
          | zero =>
              exfalso
              have positive : 0 < (entry :: entries).length := by simp
              omega
          | succ dfuel' =>
              cases F with
              | zero =>
                  exfalso
                  simp [fullTreeAux, findPath] at foundPath
              | succ F' =>
                  cases dnfrEq : Dnf.restrictAt restriction dnf with
                  | nil =>
                      exfalso
                      rw [dnfrEq] at foundPath
                      simp [fullTreeAux, findPath] at foundPath
                  | cons first restDnf =>
                      cases first with
                      | nil =>
                          exfalso
                          rw [dnfrEq] at foundPath
                          simp [fullTreeAux, findPath] at foundPath
                      | cons literal lits =>
                          have treeEq : fullTreeAux (Nat.succ F') (Dnf.restrictAt restriction dnf) =
                              graft F' (fun _ => none) (liveChain (literal :: lits)) restDnf := by
                            rw [dnfrEq]
                            exact fullTreeAux.eq_4 ..
                          rw [treeEq] at foundPath
                          obtain ⟨term, hterm⟩ :=
                            Dnf.firstLive_some_of_restrictAt_cons restriction dnf (literal :: lits)
                              restDnf (by simp) dnfrEq
                          obtain ⟨restrictedTerm, hrestricted⟩ :=
                            Term.restrictAt_some_of_not_falsified restriction term
                              (Dnf.firstLive_notFalsified hterm)
                          cases restrictedTerm with
                          | nil =>
                              exfalso
                              obtain ⟨before, after, decomp, allFalsified⟩ :=
                                Dnf.firstLive_decomp hterm
                              have collapsed : Dnf.restrictAt restriction dnf = [[]] := by
                                rw [decomp,
                                  Dnf.restrictAt_append_of_falsified restriction before allFalsified]
                                exact Dnf.restrictAt_cons_nil restriction term after hrestricted
                              rw [collapsed] at dnfrEq
                              simp at dnfrEq
                          | cons headLiteral headLits =>
                              obtain ⟨restDnf', hshape⟩ :=
                                Dnf.restrictAt_eq_cons_of_firstLive hterm hrestricted
                              have hfreeMap : headLiteral :: headLits =
                                  (Term.freeWithPositions restriction term).map Prod.fst :=
                                Term.restrictAt_eq_map_freeWithPositions restriction term hrestricted
                              have sameList : (headLiteral :: headLits) :: restDnf' =
                                  (literal :: lits) :: restDnf := by
                                rw [← hshape, dnfrEq]
                              injection sameList with sameHead sameRest
                              injection sameHead with literalEq litsEq
                              rw [literalEq, litsEq, sameRest] at hshape
                              rw [literalEq, litsEq] at hfreeMap
                              have entriesSpec :=
                                (graft_liveChain_findPath F' (literal :: lits) restDnf
                                  (fun _ => none) (entry :: entries).length (entry :: entries)
                                  foundPath).1
                              have continuationSpec :=
                                (graft_liveChain_findPath F' (literal :: lits) restDnf
                                  (fun _ => none) (entry :: entries).length (entry :: entries)
                                  foundPath).2
                              have falsifiedSpec :=
                                graft_liveChain_falsified F' (literal :: lits) restDnf
                                  (fun _ => none) (entry :: entries).length (entry :: entries)
                                  foundPath nodupPath
                              have freeMap : (Term.freeWithPositions restriction term).map Prod.fst =
                                  literal :: lits := hfreeMap.symm
                              have termNodup : (term.map Literal.index).Nodup :=
                                nodupTerms term (Dnf.firstLive_mem hterm)
                              rw [encodeFromAux.eq_3, hterm]
                              dsimp only
                              cases hfreeList : Term.freeWithPositions restriction term with
                              | nil =>
                                  exfalso
                                  rw [hfreeList] at freeMap
                                  simp at freeMap
                              | cons freeHead freeRest =>
                                  rw [hfreeList] at freeMap
                                  have freeNonempty : (freeHead :: freeRest) ≠ [] := by simp
                                  have nodupFree : ((freeHead :: freeRest).map
                                      (fun entry => entry.1.index)).Nodup := by
                                    rw [← hfreeList]
                                    exact Term.freeWithPositions_nodup restriction term termNodup
                                  set k := min (freeHead :: freeRest).length (entry :: entries).length
                                    with kDef
                                  have freeLength : (freeHead :: freeRest).length =
                                      (literal :: lits).length := by
                                    rw [← freeMap, List.length_map]
                                  have kBound : k ≤ (freeHead :: freeRest).length := by
                                    rw [kDef]; exact Nat.min_le_left ..
                                  have kPathBound : k ≤ (entry :: entries).length := by
                                    rw [kDef]; exact Nat.min_le_right ..
                                  have kPositive : 0 < k := by
                                    rw [kDef]
                                    simp only [List.length_cons]
                                    omega
                                  have covers : ∀ j, j < k →
                                      ∃ (covered : Literal inputCount) (position : Nat)
                                        (value : Bool),
                                        (freeHead :: freeRest)[j]? = some (covered, position) ∧
                                        (entry :: entries)[j]? = some (covered.index, value) := by
                                    intro j jSmall
                                    have jPath : j < (entry :: entries).length := by omega
                                    have jLits : j < (literal :: lits).length := by
                                      have bound : j < (freeHead :: freeRest).length := by omega
                                      omega
                                    obtain ⟨covered, value, litEq, pathEq⟩ :=
                                      entriesSpec j jPath jLits
                                    have mappedList : ((freeHead :: freeRest).map Prod.fst)[j]? =
                                        some covered := by
                                      rw [freeMap]
                                      exact litEq
                                    rw [List.getElem?_map] at mappedList
                                    cases hPair : (freeHead :: freeRest)[j]? with
                                    | none => rw [hPair] at mappedList; simp at mappedList
                                    | some pair =>
                                        rw [hPair] at mappedList
                                        simp only [Option.map_some, Option.some.injEq] at mappedList
                                        refine ⟨covered, pair.2, value, ?_, pathEq⟩
                                        rw [show pair = (pair.1, pair.2) from Prod.mk.eta.symm,
                                          mappedList]
                                  set chunkAdvice := (encodeChunk (freeHead :: freeRest)
                                    ((entry :: entries).take k) gamma).1 with chunkAdviceDef
                                  set chunkGamma := (encodeChunk (freeHead :: freeRest)
                                    ((entry :: entries).take k) gamma).2.1 with chunkGammaDef
                                  set chunkConsumed := (encodeChunk (freeHead :: freeRest)
                                    ((entry :: entries).take k) gamma).2.2 with chunkConsumedDef
                                  have hchunk : encodeChunk (freeHead :: freeRest)
                                      ((entry :: entries).take k) gamma =
                                      (chunkAdvice, chunkGamma, chunkConsumed) := by
                                    rw [chunkAdviceDef, chunkGammaDef, chunkConsumedDef]
                                  have chunkAdviceLength : chunkAdvice.length = k := by
                                    have := encodeChunk_advice_length (freeHead :: freeRest)
                                      ((entry :: entries).take k) gamma
                                    rw [hchunk] at this
                                    rw [this, List.length_take]
                                    omega
                                  have chunkConsumedEq : chunkConsumed = (entry :: entries).take k := by
                                    have key := encodeChunk_consumed_eq_take (freeHead :: freeRest)
                                      ((entry :: entries).take k) (entry :: entries) gamma k rfl
                                      (by rw [List.length_take]; omega) kBound
                                      (fun j jSmall covered position freeEq => by
                                        obtain ⟨covered', position', value, freeEq', pathEq⟩ :=
                                          covers j jSmall
                                        rw [freeEq'] at freeEq
                                        obtain ⟨sameCovered, samePosition⟩ :=
                                          Prod.mk.inj (Option.some.inj freeEq)
                                        subst sameCovered
                                        exact ⟨value, pathEq⟩)
                                    rw [hchunk] at key
                                    exact key
                                  -- 归纳假设
                                  have dropLengthLe : ((entry :: entries).drop k).length ≤ efuel := by
                                    simp only [List.length_drop]
                                    have : (entry :: entries).length ≤ efuel + 1 := lenFuel
                                    omega
                                  have dropLengthDecoder :
                                      ((entry :: entries).drop k).length ≤ dfuel' := by
                                    simp only [List.length_drop]
                                    have : (entry :: entries).length ≤ dfuel' + 1 := lenDecoder
                                    omega
                                  have dropFree : ∀ other ∈ (entry :: entries).drop k,
                                      DecisionTree.updateAll restriction chunkConsumed other.1 =
                                        none := by
                                    intro other otherMember
                                    have otherNotTake : other.1 ∉
                                        ((entry :: entries).take k).map Prod.fst := by
                                      intro member
                                      have combined : (((entry :: entries).take k).map Prod.fst ++
                                          ((entry :: entries).drop k).map Prod.fst).Nodup := by
                                        rw [← List.map_append, List.take_append_drop]
                                        exact nodupPath
                                      exact (List.nodup_append'.mp combined).2.2 member
                                        (List.mem_map.mpr ⟨other, otherMember, rfl⟩)
                                    rw [chunkConsumedEq,
                                      DecisionTree.updateAll_of_not_mem restriction
                                        ((entry :: entries).take k) other.1 otherNotTake]
                                    exact freeVars other (List.mem_of_mem_drop otherMember)
                                  have dropNodup :
                                      (((entry :: entries).drop k).map Prod.fst).Nodup := by
                                    rw [List.map_drop]
                                    exact List.Sublist.nodup (List.drop_sublist k _) nodupPath
                                  have dropFindPath :
                                      findPath ((entry :: entries).drop k).length
                                        (fullTreeAux F' (Dnf.restrictAt
                                          (DecisionTree.updateAll restriction chunkConsumed)
                                          dnf)) =
                                        some ((entry :: entries).drop k) := by
                                    by_cases enough : (literal :: lits).length <
                                        (entry :: entries).length
                                    · have lengthEq : (literal :: lits).length = k := by
                                        rw [kDef, ← freeLength]
                                        omega
                                      have contEq := continuationSpec enough
                                      rw [lengthEq] at contEq
                                      have dnfEq : Dnf.restrictAt
                                          (DecisionTree.updateAll restriction chunkConsumed) dnf =
                                          Dnf.restrictAt
                                            (DecisionTree.updateAll (fun _ => none)
                                              ((entry :: entries).take k)) restDnf := by
                                        rw [chunkConsumedEq]
                                        have disjointStep : ∀ index value,
                                            DecisionTree.updateAll (fun _ => none)
                                                ((entry :: entries).take k) index = some value →
                                              restriction index = none := by
                                          intro index value marked
                                          have inChunk : index ∈ ((entry :: entries).take k).map
                                              Prod.fst :=
                                            DecisionTree.mem_of_updateAll_none_some
                                              ((entry :: entries).take k) index value marked
                                          have inPath : index ∈ (entry :: entries).map Prod.fst := by
                                            rw [← List.take_append_drop k (entry :: entries),
                                              List.map_append]
                                            exact List.mem_append_left _ inChunk
                                          obtain ⟨pathEntry, entryMember, entryIndex⟩ :=
                                            List.mem_map.mp inPath
                                          rw [← entryIndex]
                                          exact freeVars pathEntry entryMember
                                        have composed := Dnf.restrictAt_restrictAt restriction
                                          (DecisionTree.updateAll (fun _ => none)
                                            ((entry :: entries).take k))
                                          disjointStep dnf
                                        rw [dnfrEq] at composed
                                        have dropped : Dnf.restrictAt
                                            (DecisionTree.updateAll (fun _ => none)
                                              ((entry :: entries).take k))
                                            ((literal :: lits) :: restDnf) =
                                            Dnf.restrictAt
                                              (DecisionTree.updateAll (fun _ => none)
                                                ((entry :: entries).take k)) restDnf := by
                                          apply Dnf.restrictAt_cons_none
                                          have falsifiedFree : Term.FalsifiedBy
                                              (DecisionTree.updateAll (fun _ => none)
                                                ((entry :: entries).take k))
                                              (literal :: lits) := by
                                            rw [← lengthEq]
                                            exact falsifiedSpec enough
                                          exact (Term.restrictAt_none_iff_falsifiedBy _ _).mpr
                                            falsifiedFree
                                        rw [dropped] at composed
                                        rw [composed, combine_updateAll]
                                        rfl
                                      rw [dnfEq]
                                      have contLength : (entry :: entries).length - k =
                                          ((entry :: entries).drop k).length := by
                                        rw [List.length_drop]
                                      rw [contLength] at contEq
                                      exact contEq
                                    · have kEq : k = (entry :: entries).length := by
                                        rw [kDef, freeLength]
                                        omega
                                      have dropEmpty : (entry :: entries).drop k = [] := by
                                        rw [kEq, List.drop_eq_nil_of_le]
                                        omega
                                      rw [dropEmpty]
                                      rfl
                                  obtain ⟨restAdvice, restGamma, restConsumed, restRecovered,
                                    restFinal, hrestEq, restAdviceLength, restConsumedEq,
                                    restStable, restDecode, restRecoveredEq, restFinalEq⟩ :=
                                    ih F' dnf
                                      (DecisionTree.updateAll restriction chunkConsumed)
                                      chunkGamma ((entry :: entries).drop k) dfuel' nodupTerms
                                      dropLengthLe dropLengthDecoder dropFree dropNodup
                                      dropFindPath
                                  -- 组装
                                  refine ⟨(chunkAdvice ++ restAdvice), restGamma,
                                    (chunkConsumed ++ restConsumed),
                                    ((((freeHead :: freeRest).take k).map
                                      (fun entry => entry.1.index)) ++ restRecovered),
                                    restFinal, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                                  · dsimp only
                                    rw [hrestEq]
                                  · rw [List.length_append, chunkAdviceLength, restAdviceLength,
                                      List.length_drop]
                                    omega
                                  · rw [chunkConsumedEq, restConsumedEq, List.take_append_drop]
                                  · intro index absent
                                    have notInDrop : index ∉
                                        ((entry :: entries).drop k).map Prod.fst := by
                                      intro member
                                      apply absent
                                      rw [← List.take_append_drop k (entry :: entries),
                                        List.map_append]
                                      exact List.mem_append_right _ member
                                    rw [restStable index notInDrop]
                                    have notInTake : index ∉
                                        ((entry :: entries).take k).map Prod.fst := by
                                      intro member
                                      apply absent
                                      rw [← List.take_append_drop k (entry :: entries),
                                        List.map_append]
                                      exact List.mem_append_left _ member
                                    exact encodeChunk_gamma_of_not_mem_consumed
                                      (freeHead :: freeRest) ((entry :: entries).take k) gamma
                                      index (by rw [hchunk]; rwa [chunkConsumedEq])
                                  · -- 解码器一步
                                    obtain ⟨head, tailAdvice, headEq⟩ :
                                        ∃ head tailAdvice,
                                          chunkAdvice = head :: tailAdvice := by
                                      cases hlist : chunkAdvice with
                                      | nil =>
                                          have positive : 0 < chunkAdvice.length := by
                                            rw [chunkAdviceLength]; exact kPositive
                                          rw [hlist] at positive
                                          simp at positive
                                      | cons head tail => exact ⟨head, tail, rfl⟩
                                    have agrees := Dnf.firstLive_image_of_live restriction
                                      (imageFunction restriction (entry :: entries) restGamma)
                                      dnf term hterm
                                      (imageFunction_extends restriction (entry :: entries)
                                        restGamma freeVars)
                                      (fun literal' member' marked => by
                                        by_cases inPath :
                                            literal'.index ∈ (entry :: entries).map Prod.fst
                                        · right
                                          rw [imageFunction_of_mem restriction (entry :: entries)
                                            restGamma literal'.index inPath]
                                          obtain ⟨position', freeMember'⟩ :=
                                            Term.exists_freeWithPositions_of_mem restriction term
                                              member' marked
                                          have satisfied := gamma_of_path_mem
                                            (free := freeHead :: freeRest)
                                            (path := entry :: entries)
                                            (gammaChunk := chunkGamma)
                                            (gammaFinal := restGamma)
                                            (range := k) (rangeEq := kDef)
                                            (nodupFree := nodupFree) (nodupPath := nodupPath)
                                            (covers := covers) (stable := restStable)
                                            (gammaSpec := fun j jSmall covered position'' freeEq => by
                                              have pairBound : j <
                                                  min (freeHead :: freeRest).length
                                                    ((entry :: entries).take k).length := by
                                                rw [List.length_take]
                                                omega
                                              exact encodeChunk_gamma_spec (freeHead :: freeRest)
                                                ((entry :: entries).take k) gamma nodupFree
                                                j pairBound covered position'' freeEq)
                                            (freeMember := by
                                              rw [← hfreeList]
                                              exact freeMember')
                                            (inPath := inPath)
                                          rw [satisfied]
                                        · left
                                          rw [imageFunction_of_not_mem restriction
                                            (entry :: entries) restGamma literal'.index inPath]
                                          exact marked)
                                    obtain ⟨chunkRecovered, chunkAssignment, decodeChunkEq,
                                      chunkRecoveredEq, chunkAssignmentEq⟩ :=
                                      decodeChunk_encodeChunk (term := term)
                                        (free := freeHead :: freeRest)
                                        (entries := (entry :: entries).take k)
                                        (gamma := gamma)
                                        (assignment :=
                                          imageFunction restriction (entry :: entries) restGamma)
                                        (tail := restAdvice)
                                        (lookup := fun literal' position' member' => by
                                          have member'' : (literal', position') ∈
                                              Term.freeWithPositions restriction term := by
                                            rw [hfreeList]
                                            exact member'
                                          exact (Term.mem_freeWithPositions restriction term
                                            member'').1)
                                        (nonempty := freeNonempty) (complete := by
                                          by_cases enough : (freeHead :: freeRest).length ≤
                                              ((entry :: entries).take k).length
                                          · left; exact enough
                                          · right
                                            have kEq : k = (entry :: entries).length := by
                                              have takeLength : ((entry :: entries).take k).length =
                                                  k := by
                                                rw [List.length_take]
                                                exact Nat.min_eq_left kPathBound
                                              have kLtFree : k < (freeHead :: freeRest).length := by
                                                rw [← takeLength]
                                                omega
                                              rw [kDef, freeLength]
                                              omega
                                            have dropEmpty : (entry :: entries).drop k = [] := by
                                              rw [kEq, List.drop_eq_nil_of_le]
                                              omega
                                            rw [dropEmpty] at restAdviceLength
                                            exact List.eq_nil_of_length_eq_zero restAdviceLength)
                                    have assignmentEq : chunkAssignment =
                                        imageFunction
                                          (DecisionTree.updateAll restriction chunkConsumed)
                                          ((entry :: entries).drop k) restGamma := by
                                      rw [chunkAssignmentEq, ← chunkConsumedDef, chunkConsumedEq,
                                        updateAll_imageFunction restriction (entry :: entries)
                                          restGamma k nodupPath]
                                    have restDecode' : decodeFromAux dfuel' dnf
                                        chunkAssignment restAdvice =
                                        some (restRecovered, restFinal) := by
                                      rw [assignmentEq]
                                      exact restDecode
                                    rw [headEq, List.cons_append, decodeFromAux.eq_4]
                                    simp only [agrees]
                                    rw [← List.cons_append, ← headEq, chunkAdviceDef,
                                      decodeChunkEq]
                                    dsimp only
                                    rw [restDecode']
                                    dsimp only
                                    rw [chunkRecoveredEq]
                                    congr 2
                                    rw [List.length_take, Nat.min_eq_left kPathBound,
                                      Nat.min_eq_right kBound]
                                  · have varsEq : ((freeHead :: freeRest).take k).map
                                        (fun entry => entry.1.index) =
                                        (((entry :: entries).take k).map Prod.fst) := by
                                      have chunkVars := encodeChunk_consumed_vars
                                        (freeHead :: freeRest) ((entry :: entries).take k) gamma
                                      rw [hchunk] at chunkVars
                                      have minEq : min (freeHead :: freeRest).length
                                          ((entry :: entries).take k).length = k := by
                                        rw [List.length_take]
                                        omega
                                      rw [minEq] at chunkVars
                                      rw [← chunkVars, chunkConsumedEq]
                                    rw [List.toFinset_append, restRecoveredEq,
                                      RandomRestriction.pathVariables, varsEq,
                                      ← List.toFinset_append, ← List.map_append,
                                      List.take_append_drop]
                                    rfl
                                  · rw [restFinalEq, chunkConsumedEq,
                                      ← DecisionTree.updateAll_append, List.take_append_drop]

end DeltaCircuit.BooleanComplexity
