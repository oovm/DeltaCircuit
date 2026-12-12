import DeltaCircuitBooleanComplexity.ModPrimePolynomial

namespace DeltaCircuit.BooleanComplexity.ModPrime

variable {p t : Nat} [Fact p.Prime] {ι : Type} [Fintype ι]

abbrev Seed (p t : Nat) (ι : Type) := Fin t → ι → ZMod p

def fingerprint (b : ι → Bool) (A : Seed p t ι) : Fin t → ZMod p :=
  fun j => ∑ i, A j i * bit p (b i)

theorem fingerprint_add (b : ι → Bool) (A B : Seed p t ι) :
    fingerprint b (A + B) = fingerprint b A + fingerprint b B := by
  funext j
  simp [fingerprint, add_mul, Finset.sum_add_distrib]

theorem fingerprint_sub (b : ι → Bool) (A B : Seed p t ι) :
    fingerprint b (A - B) = fingerprint b A - fingerprint b B := by
  funext j
  simp [fingerprint, sub_mul, Finset.sum_sub_distrib]

variable [DecidableEq ι]

/-- Varying the coefficient of one live port sets the entire response vector. -/
def perturbColumn (i : ι) (v : Fin t → ZMod p) : Seed p t ι :=
  fun j => Pi.single i (v j)

theorem fingerprint_perturbColumn {b : ι → Bool} {i : ι} (hi : b i = true)
    (v : Fin t → ZMod p) : fingerprint b (perturbColumn i v) = v := by
  funext j
  unfold fingerprint perturbColumn
  rw [Finset.sum_eq_single i]
  · simp [hi, bit]
  · intro k _ ne
    simp [Pi.single_apply, ne]
  · simp

/-- An arbitrary seed is uniquely a silent seed plus its observed response.
This counts the joint failure event without an independence assumption. -/
def silentEquiv {b : ι → Bool} {i : ι} (hi : b i = true) :
    ({A : Seed p t ι // fingerprint b A = 0} × (Fin t → ZMod p)) ≃ Seed p t ι where
  toFun pair := pair.1.val + perturbColumn i pair.2
  invFun A := (⟨A - perturbColumn i (fingerprint b A), by
    rw [fingerprint_sub, fingerprint_perturbColumn hi, sub_self]⟩, fingerprint b A)
  left_inv := by
    rintro ⟨⟨A, hA⟩, v⟩
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [fingerprint_add, hA, fingerprint_perturbColumn hi, zero_add, add_sub_cancel_right]
    · dsimp only
      rw [fingerprint_add, hA, fingerprint_perturbColumn hi, zero_add]
  right_inv A := sub_add_cancel _ _

theorem silent_count (p t : Nat) [Fact p.Prime] (b : ι → Bool) (active : ∃ i, b i = true) :
    Fintype.card {A : Seed p t ι // fingerprint b A = 0} * p ^ t =
      Fintype.card (Seed p t ι) := by
  obtain ⟨i, hi⟩ := active
  have h := Fintype.card_congr (silentEquiv (p := p) (t := t) hi)
  rw [Fintype.card_prod, Fintype.card_fun (α := Fin t) (β := ZMod p),
    ZMod.card, Fintype.card_fin] at h
  exact h

end DeltaCircuit.BooleanComplexity.ModPrime
