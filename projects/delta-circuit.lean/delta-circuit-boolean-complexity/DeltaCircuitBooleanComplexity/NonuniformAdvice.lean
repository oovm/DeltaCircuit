import DeltaCircuitBooleanComplexity.Nc0Separation
import DeltaCircuitBooleanComplexity.ModPrimeParity

namespace DeltaCircuit.BooleanComplexity

open ModPrime

/-- One nonuniform advice bit per length needs only one constant gate.
The circuit depth and size bounds are independent of the advice sequence. -/
theorem length_advice_nc0 (advice : Nat → Bool) :
    InNC0 (fun n _ => advice n) := by
  refine ⟨1, 1, 0, 0, fun n _ => ?_⟩
  have valid : ∀ j ∈ ([] : List Nat), j < n := by simp
  refine ⟨oneDisjunction n (advice n) [] valid, rfl,
    ⟨oneDisjunction_basis n _ _ valid, ?_⟩,
    (oneDisjunction_depth ..).le, by simp [Circuit.size, oneDisjunction], _,
    oneDisjunction_computes n (advice n) [] valid (fun _ => advice n) ?_⟩
  · intro i
    have lt : i.val < 1 := i.isLt
    have eq : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (show i.val = 0 by omega)
    subst i
    exact Nat.zero_le _
  · intro a x inputs
    simp

/-- Diagonalize against any countable list of candidate families. This
does not require the list to be effectively enumerable. -/
theorem nc0_escapes_enumeration (F : Nat → ∀ n, BooleanFn n) :
    ∃ f : ∀ n, BooleanFn n, InNC0 f ∧ ∀ i, f ≠ F i := by
  let advice := fun n => !(F n n (fun _ => false))
  refine ⟨fun n _ => advice n, length_advice_nc0 advice, ?_⟩
  intro i eq
  have h : Bool.not (F i i (fun _ => false)) = F i i (fun _ => false) :=
    congrFun (congrFun eq i) (fun _ => false)
  cases hval : F i i (fun _ => false) <;> simp [hval] at h

theorem ac0_strict_subset_acc0 : {f | InAC0 f} ⊂ {f | InACC0 f} := by
  have sub : ∀ {f}, InAC0Mod 2 f → InACC0 f := ac0_mod_subset_acc0 (by decide)
  refine ⟨fun _ h => sub (ac0_subset_ac0_mod 2 h), fun back => ?_⟩
  exact parity_not_in_ac0 (back (a := parity) (sub (parity_model_subset parity_in_ac0_mod2)))

/-- In particular, a lower bound against nonuniform ACC cannot supply
the reverse containment in a class whose languages have finite descriptions. -/
theorem acc0_not_subset_of_enumerated (U : Set (∀ n, BooleanFn n))
    (F : Nat → ∀ n, BooleanFn n) (covers : ∀ f ∈ U, ∃ i, F i = f) :
    ¬ {f | InACC0 f} ⊆ U := by
  obtain ⟨f, h, diag⟩ := nc0_escapes_enumeration F
  intro incl
  obtain ⟨i, hi⟩ := covers f (incl (ac0_strict_subset_acc0.1 (nc0_subset_ac0 h)))
  exact diag i hi.symm

end DeltaCircuit.BooleanComplexity
