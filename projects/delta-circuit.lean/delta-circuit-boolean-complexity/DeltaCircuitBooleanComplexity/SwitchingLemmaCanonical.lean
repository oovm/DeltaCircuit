/-
# Switching Lemma：规范限制与计数族

随机限制在自由变量上的固定值不参与语义。为了让“坏限制”与“像限制”
落在同一个可数族中，本文件把自由变量上的固定值统一规范为 `false`。

* `RandomRestriction.canonical`：规范代表；
* `RandomRestriction.IsCanonical`：规范限制；
* 规范限制与“自由集 + 自由集补上的取值”双射；
* 规范族基数 `C(n,ℓ)·2^(n-ℓ)`。
-/
import DeltaCircuitBooleanComplexity.SwitchingLemmaCounting

namespace DeltaCircuit.BooleanComplexity

namespace RandomRestriction

variable {inputCount : Nat}

/-- 把自由变量上的固定值规范为 `false`。 -/
def canonical (restriction : RandomRestriction inputCount) : RandomRestriction inputCount where
  free := restriction.free
  fixedValue := fun index => if index ∈ restriction.free then false
    else restriction.fixedValue index

/-- 规范限制：自由变量上的固定值为 `false`。 -/
def IsCanonical (restriction : RandomRestriction inputCount) : Prop :=
  ∀ index ∈ restriction.free, restriction.fixedValue index = false

@[simp] theorem canonical_free (restriction : RandomRestriction inputCount) :
    (canonical restriction).free = restriction.free := rfl

theorem canonical_isCanonical (restriction : RandomRestriction inputCount) :
    (canonical restriction).IsCanonical := by
  intro index member
  exact if_pos member

theorem canonical_of_canonical {restriction : RandomRestriction inputCount}
    (canonicalRestriction : restriction.IsCanonical) :
    canonical restriction = restriction := by
  rcases restriction with ⟨free, fixedValue⟩
  simp only [IsCanonical] at canonicalRestriction
  have fixedEq : (fun index => if index ∈ free then false else fixedValue index) = fixedValue := by
    funext index
    by_cases member : index ∈ free
    · rw [if_pos member, canonicalRestriction index member]
    · rw [if_neg member]
  simp only [canonical, fixedEq]

/-- 规范化不改变部分赋值语义。 -/
theorem canonical_asFunction (restriction : RandomRestriction inputCount) :
    (canonical restriction).asFunction = restriction.asFunction := by
  funext index
  by_cases member : index ∈ restriction.free
  · simp [asFunction, canonical, member]
  · simp [asFunction, canonical, member]

/-- 规范化是幂等的。 -/
theorem canonical_idempotent (restriction : RandomRestriction inputCount) :
    canonical (canonical restriction) = canonical restriction :=
  canonical_of_canonical (canonical_isCanonical restriction)

theorem freeCount_canonical (restriction : RandomRestriction inputCount) :
    (canonical restriction).freeCount = restriction.freeCount := rfl

end RandomRestriction

/-- 规范限制族：自由集大小恰为 `ℓ`。 -/
abbrev CanonicalFamily (inputCount freeCount : Nat) :=
  { restriction : RandomRestriction inputCount //
    restriction.IsCanonical ∧ restriction.free.card = freeCount }

namespace RandomRestriction

variable {inputCount : Nat}

/-- 规范限制与“自由集 + 补集取值”的双射。 -/
def canonicalFamilyEquiv (inputCount freeCount : Nat) :
    CanonicalFamily inputCount freeCount ≃
      (Σ freeSet : { freeSet : Finset (Fin inputCount) // freeSet.card = freeCount },
        { index : Fin inputCount // index ∉ freeSet.val } → Bool) where
  toFun restriction :=
    ⟨⟨restriction.val.free, restriction.property.2⟩,
      fun index => restriction.val.fixedValue index.val⟩
  invFun pair :=
    ⟨{ free := pair.1.val
       fixedValue := fun index =>
         if member : index ∈ pair.1.val then false else pair.2 ⟨index, member⟩ },
      ⟨fun index member => by
        show (if member' : index ∈ pair.1.val then false else pair.2 ⟨index, member'⟩) = false
        rw [dif_pos member],
        pair.1.property⟩⟩
  left_inv restriction := by
    obtain ⟨⟨free, fixedValue⟩, canonicalRestriction, cardRestriction⟩ := restriction
    simp only [IsCanonical] at canonicalRestriction
    apply Subtype.ext
    have fixedEq : (fun index => if member : index ∈ free then false
        else (fun point : { point : Fin inputCount // point ∉ free } =>
          fixedValue point.val) ⟨index, member⟩) = fixedValue := by
      funext index
      by_cases member : index ∈ free
      · rw [dif_pos member, canonicalRestriction index member]
      · rw [dif_neg member]
    simp only [fixedEq]
  right_inv pair := by
    obtain ⟨⟨free, cardFree⟩, values⟩ := pair
    apply Sigma.ext
    · rfl
    · have valuesEq : (fun index : { index : Fin inputCount // index ∉ free } =>
        if member : index.val ∈ free then false else values ⟨index.val, member⟩) = values := by
        funext index
        rw [dif_neg index.property]
      exact heq_of_eq valuesEq

/-- 规范族的有限性。 -/
instance canonicalFamilyFintype (inputCount freeCount : Nat) :
    Fintype (CanonicalFamily inputCount freeCount) :=
  Fintype.ofEquiv _ (canonicalFamilyEquiv inputCount freeCount).symm

/-- 规范限制族的基数：`C(n,ℓ)·2^(n-ℓ)`。 -/
theorem card_canonicalFamily (inputCount freeCount : Nat) :
    Fintype.card (CanonicalFamily inputCount freeCount) =
      Nat.choose inputCount freeCount * 2 ^ (inputCount - freeCount) := by
  rw [Fintype.card_congr (canonicalFamilyEquiv inputCount freeCount)]
  rw [Fintype.card_sigma]
  have summand : ∀ freeSet : { freeSet : Finset (Fin inputCount) // freeSet.card = freeCount },
      Fintype.card ({ index : Fin inputCount // index ∉ freeSet.val } → Bool) =
        2 ^ (inputCount - freeCount) := by
    intro freeSet
    rw [Fintype.card_fun, Fintype.card_bool]
    have complementCard : Fintype.card { index : Fin inputCount // index ∉ freeSet.val } =
        inputCount - freeCount := by
      let equiv : { index : Fin inputCount // index ∉ freeSet.val } ≃ ↥(freeSet.valᶜ) := {
        toFun index := ⟨index.val, by
          rw [Finset.mem_compl]
          exact index.property⟩
        invFun index := ⟨index.val, by
          have member := index.property
          rw [Finset.mem_compl] at member
          exact member⟩
        left_inv _ := rfl
        right_inv _ := rfl }
      rw [Fintype.card_congr equiv, Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
        freeSet.property]
    rw [complementCard]
  rw [Finset.sum_congr rfl (fun freeSet _ => summand freeSet)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Nat.nsmul_eq_mul]
  simp only [Fintype.card_fin]

end RandomRestriction

end DeltaCircuit.BooleanComplexity
