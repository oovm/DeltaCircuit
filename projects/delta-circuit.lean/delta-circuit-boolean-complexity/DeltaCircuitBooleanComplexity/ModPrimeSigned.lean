import DeltaCircuitBooleanComplexity.ModPrimeOr

namespace DeltaCircuit.BooleanComplexity.ModPrime

open MvPolynomial

variable {p t D : Nat} [Fact p.Prime] {σ ι : Type} [Fintype ι]

/-- Each port may be complemented; the final complement gives AND by De Morgan. -/
noncomputable def signedPoly (neg : Bool) (P : Poly p σ) : Poly p σ :=
  if neg then oneMinus P else P

theorem signedPoly_degree (neg : Bool) (P : Poly p σ) :
    (signedPoly neg P).totalDegree ≤ P.totalDegree := by
  cases neg
  · exact le_rfl
  · exact degree_oneMinus P

theorem signedPoly_eval (neg : Bool) (P : Poly p σ) (x : σ → ZMod p)
    (b : Bool) (h : eval x P = bit p b) :
    eval x (signedPoly neg P) = bit p (b != neg) := by
  cases neg <;> simp [signedPoly, h, bit_not]

noncomputable def signedOr (A : Seed p t ι) (P : ι → Poly p σ)
    (sign : ι → Bool) (invert : Bool) : Poly p σ :=
  signedPoly invert (orPoly A fun i => signedPoly (sign i) (P i))

theorem signedOr_degree (A : Seed p t ι) (P : ι → Poly p σ)
    (sign : ι → Bool) (invert : Bool) (bound : ∀ i, (P i).totalDegree ≤ D) :
    (signedOr A P sign invert).totalDegree ≤ t * ((p - 1) * D) :=
  (signedPoly_degree _ _).trans (orPoly_degree _ _
    (fun i => (signedPoly_degree _ _).trans (bound i)))

def anyPort (b : ι → Bool) : Bool := decide (∃ i, b i = true)

/-- Bad seeds depend only on the true gate input, regardless of how the child
polynomials were obtained. This is what permits a union bound across a DAG. -/
def Miss (b : ι → Bool) (A : Seed p t ι) : Prop :=
  (∃ i, b i = true) ∧ fingerprint b A = 0

instance (b : ι → Bool) (A : Seed p t ι) : Decidable (Miss b A) := by
  unfold Miss
  infer_instance

theorem miss_bound [DecidableEq ι] (p t : Nat) [Fact p.Prime] (b : ι → Bool) :
    Fintype.card {A : Seed p t ι // Miss b A} * p ^ t ≤ Fintype.card (Seed p t ι) := by
  by_cases active : ∃ i, b i = true
  · have inj : Function.Injective (fun z : {A : Seed p t ι // Miss b A} =>
        (⟨z.val, z.property.2⟩ : {A : Seed p t ι // fingerprint b A = 0})) :=
      fun _ _ eq => Subtype.ext (congrArg (fun z : {A : Seed p t ι // fingerprint b A = 0} => z.val) eq)
    exact (Nat.mul_le_mul_right _ (Fintype.card_le_of_injective _ inj)).trans
      (silent_count p t b active).le
  · have empty : IsEmpty {A : Seed p t ι // Miss b A} := ⟨fun z => active z.property.1⟩
    simp

theorem signedOr_correct (A : Seed p t ι) (P : ι → Poly p σ)
    (sign : ι → Bool) (invert : Bool) (x : σ → ZMod p) (b : ι → Bool)
    (inputs : ∀ i, eval x (P i) = bit p (b i))
    (good : ¬ Miss (fun i => b i != sign i) A) :
    eval x (signedOr A P sign invert) = bit p (anyPort (fun i => b i != sign i) != invert) := by
  apply signedPoly_eval
  let v := fun i => b i != sign i
  have hin (i : ι) : eval x (signedPoly (sign i) (P i)) = bit p (v i) :=
    signedPoly_eval _ _ _ _ (inputs i)
  change eval x (orPoly A _) = bit p (anyPort v)
  by_cases active : ∃ i, v i = true
  · have detected : fingerprint v A ≠ 0 := fun h => good ⟨active, h⟩
    rw [orPoly_eval A _ x v hin, if_neg detected]
    simp [anyPort, active, bit]
  · have zeros (i : ι) : eval x (signedPoly (sign i) (P i)) = 0 := by
      rw [hin]
      simp [bit, show v i ≠ true from fun h => active ⟨i, h⟩]
    rw [orPoly_zero A _ x zeros]
    simp [anyPort, bit, active]

end DeltaCircuit.BooleanComplexity.ModPrime
