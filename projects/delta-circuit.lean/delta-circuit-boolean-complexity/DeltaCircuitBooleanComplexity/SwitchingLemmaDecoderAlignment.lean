/-
# Switching Lemma：解码器行进时的首活项一致性

解码器从像限制出发，逐块恢复路径变量。它用 `firstLive` 选择当前项，
因此需要保证：在像赋值下选出的首活项与编码器在原限制下选出的首活项相同。

本文件给出这一一致性的核心引理：

* 像赋值强化原限制时，被否证的项仍被否证；
* 当前首活项的自由文字在像赋值下只有“自由”或“满足”两种可能；
* 由此 `firstLive` 在像赋值下选出同一个项。
-/
import DeltaCircuitBooleanComplexity.SwitchingLemmaEncoderSpec

namespace DeltaCircuit.BooleanComplexity

namespace Dnf

variable {inputCount : Nat}

/-- 像赋值强化原限制且满足当前首活项自由文字时，首活项不变。 -/
theorem firstLive_image_of_live (restriction image : Fin inputCount → Option Bool)
    (dnf : Dnf inputCount) (term : Term inputCount)
    (found : firstLive restriction dnf = some term)
    (strengthens : ∀ index value, restriction index = some value → image index = some value)
    (satisfies : ∀ literal ∈ term, restriction literal.index = none →
      image literal.index = none ∨ image literal.index = some literal.value) :
    firstLive image dnf = some term := by
  induction dnf with
  | nil => simp [firstLive] at found
  | cons head rest inductionHypothesis =>
      rw [firstLive_cons] at found ⊢
      by_cases falsified : Term.FalsifiedBy restriction head
      · rw [if_pos falsified] at found
        have imageFalsified : Term.FalsifiedBy image head :=
          Term.falsifiedBy_mono strengthens falsified
        rw [if_pos imageFalsified]
        exact inductionHypothesis found
      · rw [if_neg falsified] at found
        simp only [Option.some.injEq] at found
        subst found
        rw [if_neg]
        intro imageFalsified
        rw [Term.FalsifiedBy, Term.falsifiedBy_eq_true_iff] at imageFalsified
        obtain ⟨literal, member, fixed⟩ := imageFalsified
        cases marked : restriction literal.index with
        | some value =>
            have sameValue : value = !literal.value := by
              have strengthened := strengthens literal.index value marked
              rw [strengthened] at fixed
              exact Option.some.inj fixed
            exact falsified (by
              rw [Term.FalsifiedBy, Term.falsifiedBy_eq_true_iff]
              exact ⟨literal, member, by rw [marked, sameValue]⟩)
        | none =>
            rcases satisfies literal member marked with free | satisfied
            · rw [free] at fixed
              simp at fixed
            · have equal : literal.value = !literal.value := by
                rw [satisfied] at fixed
                exact Option.some.inj fixed
              exact Bool.not_ne_self literal.value equal.symm

end Dnf

/-- 路径变量在原限制下自由时，像赋值强化原限制。 -/
theorem imageFunction_extends (restriction : Fin inputCount → Option Bool)
    (path : List (Fin inputCount × Bool)) (gamma : Fin inputCount → Bool)
    (free : ∀ entry ∈ path, restriction entry.1 = none) :
    ∀ index value, restriction index = some value →
      imageFunction restriction path gamma index = some value := by
  intro index value marked
  unfold imageFunction
  by_cases member : index ∈ RandomRestriction.pathVariables path
  · exfalso
    rw [RandomRestriction.pathVariables, List.mem_toFinset] at member
    obtain ⟨entry, entryMember, entryValue⟩ := List.mem_map.mp member
    rw [← entryValue] at marked
    rw [free entry entryMember] at marked
    simp at marked
  · simp [member, marked]

/-- 不在路径上的变量在像赋值下保持原限制的值。 -/
theorem imageFunction_of_not_mem (restriction : Fin inputCount → Option Bool)
    (path : List (Fin inputCount × Bool)) (gamma : Fin inputCount → Bool)
    (index : Fin inputCount) (absent : index ∉ RandomRestriction.pathVariables path) :
    imageFunction restriction path gamma index = restriction index := by
  simp [imageFunction, absent]

/-- 路径变量在像赋值下取 `gamma` 值。 -/
theorem imageFunction_of_mem (restriction : Fin inputCount → Option Bool)
    (path : List (Fin inputCount × Bool)) (gamma : Fin inputCount → Bool)
    (index : Fin inputCount) (member : index ∈ RandomRestriction.pathVariables path) :
    imageFunction restriction path gamma index = some (gamma index) := by
  simp [imageFunction, member]

end DeltaCircuit.BooleanComplexity
