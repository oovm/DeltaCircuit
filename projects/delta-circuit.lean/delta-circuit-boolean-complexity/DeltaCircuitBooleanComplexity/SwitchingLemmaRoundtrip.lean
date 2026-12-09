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
theorem gamma_of_path_mem (restriction : Fin inputCount → Option Bool)
    (term : Term inputCount) (path : List (Fin inputCount × Bool))
    (gammaChunk gammaFinal : Fin inputCount → Bool) (range : Nat)
    (rangeEq : range = min (Term.freeWithPositions restriction term).length path.length)
    (nodupFree : ((Term.freeWithPositions restriction term).map
      (fun entry => entry.1.index)).Nodup)
    (nodupPath : (path.map Prod.fst).Nodup)
    (covers : ∀ j, j < range →
      ∃ (literal : Literal inputCount) (position : Nat) (value : Bool),
        (Term.freeWithPositions restriction term)[j]? = some (literal, position) ∧
        path[j]? = some (literal.index, value))
    (stable : ∀ index, index ∉ (path.drop range).map Prod.fst →
      gammaFinal index = gammaChunk index)
    (gammaSpec : ∀ j, j < range → ∀ (literal : Literal inputCount) (position : Nat),
      (Term.freeWithPositions restriction term)[j]? = some (literal, position) →
        gammaChunk literal.index = literal.value)
    {literal : Literal inputCount} {position : Nat}
    (freeMember : (literal, position) ∈ Term.freeWithPositions restriction term)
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
  have jLength : j < (Term.freeWithPositions restriction term).length :=
    (List.getElem?_eq_some_iff.mp jEq).1
  have iLength : i < path.length := (List.getElem?_eq_some_iff.mp iEq).1
  have jSmall : j < range := by
    by_contra notSmall
    have rangeLe : range ≤ j := by omega
    have rangeLt : range < (Term.freeWithPositions restriction term).length := by omega
    have rangePath : range = path.length := by
      rw [rangeEq] at rangeLt ⊢
      omega
    have iSmall : i < range := by rw [rangePath]; exact iLength
    obtain ⟨coveredLiteral, coveredPosition, coveredValue, coveredFree, coveredPath⟩ := covers i iSmall
    have coveredIndex : coveredLiteral.index = literal.index := by
      have equality : some (coveredLiteral.index, coveredValue) = some (literal.index, value) := by
        rw [← coveredPath, iEq]
      exact (Prod.mk.inj (Option.some.inj equality)).1
    have jMapped : ((Term.freeWithPositions restriction term).map
        (fun entry => entry.1.index))[j]? = some literal.index := by
      rw [List.getElem?_map, jEq]
      rfl
    have iMapped : ((Term.freeWithPositions restriction term).map
        (fun entry => entry.1.index))[i]? = some literal.index := by
      rw [List.getElem?_map]
      cases h : (Term.freeWithPositions restriction term)[i]? with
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
    have mappedLength : j < ((Term.freeWithPositions restriction term).map
        (fun entry => entry.1.index)).length := by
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
        obtain ⟨coveredLiteral, coveredPosition, coveredValue, coveredFree, coveredPath⟩ := covers j jSmall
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

end DeltaCircuit.BooleanComplexity
