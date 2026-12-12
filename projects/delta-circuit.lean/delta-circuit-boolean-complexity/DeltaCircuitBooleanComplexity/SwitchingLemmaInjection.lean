/-
# Switching Lemma：坏限制的编码单射

把坏限制的 roundtrip 包装为计数所需的单射陈述：

对每个坏限制 `ρ`（自由变量数 `ℓ`、全查询树高度至少 `d`），存在一条长度 `d` 的路径，
使编码器把它编码为“像限制 + 建议序列”，而解码器从这两者恢复 `ρ`。
因此 `ρ` 由 `(像限制, 建议序列)` 唯一确定。
-/
import DeltaCircuitBooleanComplexity.SwitchingLemmaRoundtrip
import DeltaCircuitBooleanComplexity.SwitchingLemmaFullTreeNodup

namespace DeltaCircuit.BooleanComplexity

/-- 坏限制的编码：路径、建议与像限制，解码器恢复原限制。 -/
theorem decode_encode_bad (dnf : Dnf inputCount) (restriction : RandomRestriction inputCount)
    (depth : Nat) (nodupTerms : Dnf.TermsNodup dnf) (bad : dnf.IsBad restriction depth) :
    ∃ (path : List (Fin inputCount × Bool)) (advice : List (SwitchingAdvice inputCount))
      (gamma : Fin inputCount → Bool) (consumed : List (Fin inputCount × Bool))
      (decoded : RandomRestriction inputCount),
      path.length = depth ∧
      (∀ entry ∈ path, entry.1 ∈ restriction.free) ∧
      (path.map Prod.fst).Nodup ∧
      advice.length = depth ∧
      encodeFrom dnf restriction.asFunction (fun _ => false) path = (advice, gamma, consumed) ∧
      decode dnf (RandomRestriction.image restriction path gamma) advice = some decoded ∧
      decoded.free = restriction.free ∧
      (∀ index, index ∉ restriction.free →
        decoded.fixedValue index = restriction.fixedValue index) := by
  obtain ⟨path, foundPath⟩ := DecisionTree.exists_findPath_of_isBad restriction dnf depth bad
  have pathLength : path.length = depth := DecisionTree.findPath_length depth _ foundPath
  rw [← pathLength] at foundPath
  set restricted := Dnf.restrict restriction dnf with restrictedDef
  have treeEq : DecisionTree.fullTree restricted =
      DecisionTree.fullTreeAux (restricted.length + 1)
        (Dnf.restrictAt restriction.asFunction dnf) := rfl
  have nodupRestricted : Dnf.TermsNodup restricted := by
    rw [restrictedDef]
    exact Dnf.termsNodup_restrictAt restriction.asFunction dnf nodupTerms
  have nodupPath : (path.map Prod.fst).Nodup :=
    DecisionTree.fullTree_nodup_path restricted nodupRestricted foundPath
  have pathFree : ∀ entry ∈ path, restriction.asFunction entry.1 = none := by
    intro entry entryMember
    have query := DecisionTree.findPath_queries path.length (DecisionTree.fullTree restricted)
      foundPath entry entryMember
    have query' : (DecisionTree.fullTreeAux (restricted.length + 1)
        (Dnf.restrictAt restriction.asFunction dnf)).Queries entry.1 := by
      rw [← treeEq]
      exact query
    exact DecisionTree.fullTreeAux_queries_free_under_restricted (restricted.length + 1)
      restriction.asFunction dnf entry.1 query'
  have pathFreeMembership : ∀ entry ∈ path, entry.1 ∈ restriction.free := by
    intro entry entryMember
    have asFun := pathFree entry entryMember
    by_contra notFree
    have someValue : restriction.asFunction entry.1 = some (restriction.fixedValue entry.1) := by
      simp [RandomRestriction.asFunction, notFree]
    rw [someValue] at asFun
    simp at asFun
  have subset : RandomRestriction.pathVariables path ⊆ restriction.free := by
    intro index member
    rw [RandomRestriction.pathVariables, List.mem_toFinset] at member
    obtain ⟨entry, entryMember, entryIndex⟩ := List.mem_map.mp member
    rw [← entryIndex]
    exact pathFreeMembership entry entryMember
  obtain ⟨advice, gammaFinal, consumed, recovered, final, encodeEq, adviceLength, consumedEq,
    stable, decodeEquality, recoveredEq, finalEq⟩ :=
    decode_encode_aux depth (restricted.length + 1) dnf restriction.asFunction
      (fun _ => false) path depth nodupTerms (by rw [pathLength]) (by rw [pathLength])
      pathFree nodupPath (by rw [← treeEq]; exact foundPath)
  have decodeFromEq : decodeFrom dnf
      (RandomRestriction.image restriction path gammaFinal).asFunction advice =
      some (recovered, final) := by
    unfold decodeFrom
    rw [RandomRestriction.image_asFunction, adviceLength, pathLength]
    exact decodeEquality
  let decoded : RandomRestriction inputCount :=
    { free := (RandomRestriction.image restriction path gammaFinal).free ∪ recovered.toFinset
      fixedValue := fun index => (final index).getD false }
  have decodeResult : decode dnf (RandomRestriction.image restriction path gammaFinal) advice =
      some decoded := by
    unfold decode
    rw [decodeFromEq]
  have encodeResult : encodeFrom dnf restriction.asFunction (fun _ => false) path =
      (advice, gammaFinal, consumed) := by
    unfold encodeFrom
    rw [pathLength]
    exact encodeEq
  refine ⟨path, advice, gammaFinal, consumed, decoded, pathLength, pathFreeMembership, nodupPath,
    adviceLength.trans pathLength, encodeResult, decodeResult, ?_, ?_⟩
  · show (RandomRestriction.image restriction path gammaFinal).free ∪ recovered.toFinset =
      restriction.free
    rw [RandomRestriction.image_free, recoveredEq]
    exact Finset.sdiff_union_of_subset subset
  · intro index notFree
    show (final index).getD false = restriction.fixedValue index
    have notInPath : index ∉ RandomRestriction.pathVariables path := by
      intro member
      exact notFree (subset member)
    have updateEq : DecisionTree.updateAll restriction.asFunction path index =
        restriction.asFunction index :=
      DecisionTree.updateAll_of_not_mem restriction.asFunction path index
        (fun member => notInPath (by
          rw [RandomRestriction.pathVariables, List.mem_toFinset]
          exact member))
    have asFun : restriction.asFunction index = some (restriction.fixedValue index) := by
      simp [RandomRestriction.asFunction, notFree]
    rw [finalEq, updateEq, asFun]
    rfl

end DeltaCircuit.BooleanComplexity
