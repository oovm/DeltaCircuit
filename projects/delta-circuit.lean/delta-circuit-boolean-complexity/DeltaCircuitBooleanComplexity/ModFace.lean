import DeltaCircuitBooleanComplexity.Ac0CircuitBound
import DeltaCircuitBooleanComplexity.Mod3
import DeltaCircuitBooleanComplexity.ModPrimePolynomial

namespace DeltaCircuit.BooleanComplexity

open Finset Ac0Formula ModPrime

variable {n m q d : Nat}

theorem weight_flip_zero (x : Fin n → Bool) (i : Fin n) (hi : x i = false) :
    inputWeight (flipInput x i) = inputWeight x + 1 := by
  unfold inputWeight
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j =>
    (if x j then 1 else 0 : Nat)) (mem_univ i)]
  have same : ∑ j ∈ univ.erase i, (if flipInput x i j then 1 else 0 : Nat) =
      ∑ j ∈ univ.erase i, (if x j then 1 else 0 : Nat) := by
    refine sum_congr rfl fun j hj => ?_
    rw [flipInput_other x (mem_erase.mp hj).1]
  simp [same, hi]

/-- An oriented face contains a monotone path through consecutive
weights starting from the weight contributed by the fixed coordinates. -/
theorem IsFace.weight_path {E : CubeMap m n} (h : IsFace E) (k : Nat) (hk : k ≤ m) :
    ∃ x : Fin m → Bool, (∀ i, x i = true ↔ i.val < k) ∧
      inputWeight (E x) = inputWeight (E (fun _ => false)) + k := by
  induction k with
  | zero => exact ⟨fun _ => false, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨x, bits, wt⟩ := ih (by omega)
    let i : Fin m := ⟨k, hk⟩
    have off : x i = false := Bool.eq_false_iff.mpr (fun t => (Nat.lt_irrefl k) ((bits i).mp t))
    obtain ⟨j, coord, flip⟩ := h i
    refine ⟨flipInput x i, ?_, ?_⟩
    · intro l
      by_cases eq : l = i
      · subst l
        simp [off, i]
      · rw [flipInput_other x eq, bits]
        have ne : l.val ≠ k := fun he => eq (Fin.ext he)
        omega
    · rw [flip x, weight_flip_zero _ j ((coord x).trans off), wt, Nat.add_assoc]

theorem not_dvd_succ {a : Nat} (hq : 2 ≤ q) (ha : q ∣ a) : ¬ q ∣ a+1 := by
  intro hb
  have one : q ∣ 1 := by simpa using Nat.dvd_sub hb ha
  have := Nat.le_of_dvd Nat.zero_lt_one one
  omega

theorem mod_flip_at_multiple (hq : 2 ≤ q) (x : Fin n → Bool) (hx : q ∣ inputWeight x)
    (i : Fin n) : modGate q (flipInput x i) ≠ modGate q x := by
  have miss : ¬ q ∣ inputWeight (flipInput x i) := by
    cases hi : x i with
    | false =>
      rw [weight_flip_zero x i hi]
      exact not_dvd_succ hq hx
    | true =>
      have undo : flipInput (flipInput x i) i = x := by
        funext j
        by_cases h : j = i <;> simp [flipInput, h]
      have hw := weight_flip_zero (flipInput x i) i (by simp [hi])
      rw [undo] at hw
      exact fun h => not_dvd_succ hq h (hw ▸ hx)
  change decide (q ∣ inputWeight (flipInput x i)) ≠ decide (q ∣ inputWeight x)
  simp [miss, hx]

theorem mod_face_sensitive (hq : 2 ≤ q) (hd : q ≤ d) :
    FaceSensitive d (modGate q : BooleanFn n) := by
  intro p E hp face
  let b := inputWeight (E (fun _ => false))
  have hr := Nat.mod_lt b (by omega : 0 < q)
  obtain ⟨x, _, weight⟩ := face.weight_path (q - b % q) (by omega)
  have hit : q ∣ inputWeight (E x) := by
    rw [weight]
    change q ∣ b + (q - b % q)
    refine ⟨b / q + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div b q
    omega
  refine ⟨x, fun i => ?_⟩
  obtain ⟨j, _, flip⟩ := face i
  rw [flip x]
  exact mod_flip_at_multiple hq _ hit j

end DeltaCircuit.BooleanComplexity
