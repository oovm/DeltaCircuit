/-
# Switching Lemma：限制族的基数

计数论证需要限制族的精确基数：

`|{ρ | freeCount ρ = ℓ}| = C(n, ℓ) · 2^n`

以及与路径对应的“像限制”：自由集删去路径变量，路径变量固定为满足值。
本文件给出基数和像限制的自由变量数。
-/
import DeltaCircuitBooleanComplexity.SwitchingLemmaFreeVars
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators

namespace DeltaCircuit.BooleanComplexity

/-- 自由变量数恰为 `freeCount` 的随机限制。 -/
abbrev RestrictionFamily (inputCount freeCount : Nat) :=
  { restriction : RandomRestriction inputCount // restriction.free.card = freeCount }

/-- 随机限制类型是有限的（通过自由集与固定值的笛卡尔积）。 -/
instance randomRestrictionFintype (inputCount : Nat) : Fintype (RandomRestriction inputCount) :=
  Fintype.ofEquiv (Finset (Fin inputCount) × (Fin inputCount → Bool))
    { toFun := fun pair => ⟨pair.1, pair.2⟩
      invFun := fun restriction => (restriction.free, restriction.fixedValue)
      left_inv := fun pair => rfl
      right_inv := fun restriction => rfl }

/-- 限制族与“自由集 + 全变量固定值”的双射。 -/
def restrictionFamilyEquiv (inputCount freeCount : Nat) :
    RestrictionFamily inputCount freeCount ≃
      (Σ _ : { freeSet : Finset (Fin inputCount) // freeSet.card = freeCount },
        (Fin inputCount → Bool)) where
  toFun restriction :=
    ⟨⟨restriction.val.free, restriction.property⟩, restriction.val.fixedValue⟩
  invFun pair :=
    ⟨⟨pair.1.val, pair.2⟩, pair.1.property⟩
  left_inv restriction := by
    rcases restriction with ⟨⟨freeSet, fixedValue⟩, property⟩
    rfl
  right_inv pair := by
    rcases pair with ⟨⟨freeSet, property⟩, fixedValue⟩
    rfl

/-- 限制族的基数。 -/
theorem card_restrictionFamily (inputCount freeCount : Nat) :
    Fintype.card (RestrictionFamily inputCount freeCount) =
      Nat.choose inputCount freeCount * 2 ^ inputCount := by
  rw [Fintype.card_congr (restrictionFamilyEquiv inputCount freeCount)]
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Finset.sum_const,
    Finset.card_univ, Fintype.card_finset_len, Nat.nsmul_eq_mul]

namespace RandomRestriction

variable {inputCount : Nat}

/-- 路径变量集合。 -/
def pathVariables (path : List (Fin inputCount × Bool)) : Finset (Fin inputCount) :=
  (path.map Prod.fst).toFinset

/-- 把路径变量固定为`values`给出的值、从自由集中删除这些变量的像限制。 -/
def image (restriction : RandomRestriction inputCount)
    (path : List (Fin inputCount × Bool)) (values : Fin inputCount → Bool) :
    RandomRestriction inputCount where
  free := restriction.free \ pathVariables path
  fixedValue := fun index =>
    if index ∈ pathVariables path then values index else restriction.fixedValue index

@[simp] theorem image_free (restriction : RandomRestriction inputCount)
    (path : List (Fin inputCount × Bool)) (values : Fin inputCount → Bool) :
    (image restriction path values).free = restriction.free \ pathVariables path := rfl

/-- 路径变量都在自由集中时，像限制的自由变量数恰为原数减路径长度。 -/
theorem freeCount_image (restriction : RandomRestriction inputCount)
    (path : List (Fin inputCount × Bool)) (values : Fin inputCount → Bool)
    (free : ∀ entry ∈ path, entry.1 ∈ restriction.free)
    (nodup : (path.map Prod.fst).Nodup) :
    (image restriction path values).freeCount =
      restriction.freeCount - path.length := by
  have subset : (path.map Prod.fst).toFinset ⊆ restriction.free := by
    intro index member
    rw [List.mem_toFinset] at member
    obtain ⟨entry, entryMember, entryValue⟩ := List.mem_map.mp member
    rw [← entryValue]
    exact free entry entryMember
  have cardEquation : (restriction.free \ (path.map Prod.fst).toFinset).card =
      restriction.free.card - path.length := by
    rw [Finset.card_sdiff_of_subset subset, List.toFinset_card_of_nodup nodup,
      List.length_map]
  show (restriction.free \ (path.map Prod.fst).toFinset).card =
    restriction.free.card - path.length
  exact cardEquation

end RandomRestriction

end DeltaCircuit.BooleanComplexity
