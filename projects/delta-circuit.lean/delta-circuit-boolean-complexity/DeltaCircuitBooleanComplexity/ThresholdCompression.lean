import DeltaCircuitBooleanComplexity.ThresholdResidue

namespace DeltaCircuit.BooleanComplexity.ModPrime

open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n w d p : Nat}

/-- Gather equal input ports without losing their multiplicities. -/
theorem group_count (src : ι → κ) (b : κ → Bool) :
    (∑ i, if b (src i) then 1 else 0 : Nat) =
      ∑ j ∈ univ.image src, if b j then (univ.filter fun i => src i = j).card else 0 := by
  have h := sum_fiberwise_of_maps_to' (s := univ) (t := univ.image src) (g := src)
    (fun i hi => mem_image_of_mem src hi) (fun j => (if b j then 1 else 0 : Nat))
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  cases hb : b j <;> simp

/-- A modular gate only sees the residue of the multiplicity of each
source. The cost depends on the number of wires, not on the port list. -/
theorem compressed_mod (src : ι → κ) (b : κ → BooleanFn n) (hp : 0 < p)
    (two : 2 ≤ w) (width : Fintype.card κ * p < w)
    (sub : ∀ i, Threshold n w d (b (src i))) :
    Threshold n w (d+3) (fun x => modGate p (fun i => b (src i) x)) := by
  let s := univ.image src
  let a := fun j => (univ.filter fun i => src i = j).card
  have eq : (fun x => modGate p (fun i => b (src i) x)) =
      (fun x => decide (p ∣ ∑ j ∈ s, if b j x then a j % p else 0)) := by
    funext x
    rw [Bool.eq_iff_iff, modGate, decide_eq_true_eq, decide_eq_true_eq,
      group_count src (fun j => b j x), Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    rw [sum_nat_mod]
    have same (j : κ) : (if b j x then a j else 0) % p =
        (if b j x then a j % p else 0) := by cases h : b j x <;> simp
    change (∑ j ∈ s, (if b j x then a j else 0) % p) % p = 0 ↔ _
    simp only [same]
  rw [eq]
  refine Threshold.residue p s (fun j => a j % p) b two ?_ ?_
  · calc
      _ ≤ ∑ _ ∈ s, p := sum_le_sum fun j _ => (Nat.mod_lt (a j) hp).le
      _ = s.card * p := by simp
      _ ≤ _ := Nat.mul_le_mul_right p (card_le_univ s)
      _ < _ := width
  · intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact sub i

/-- Deduplicate signed literals, not just wires: the two polarities
of a wire are different arguments to a disjunction. -/
theorem compressed_or (src : ι → κ) (b : κ → BooleanFn n) (sign : ι → Bool)
    (width : Fintype.card κ * 2 ≤ w) (sub : ∀ i, Threshold n w d (b (src i))) :
    Threshold n w (d+1) (fun x => anyPort (fun i => b (src i) x != sign i)) := by
  let f := fun i => (src i, sign i)
  let s := univ.image f
  let lit := fun j : κ × Bool => fun x => b j.1 x != j.2
  have eq : (fun x => anyPort (fun i => b (src i) x != sign i)) =
      (fun x => decide (∃ j ∈ s, lit j x = true)) := by
    funext x
    rw [Bool.eq_iff_iff, anyPort_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨i, h⟩
      exact ⟨f i, mem_image_of_mem _ (mem_univ i), h⟩
    · rintro ⟨j, hj, h⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact ⟨i, h⟩
  rw [eq]
  refine Threshold.disjunction s lit ((card_le_univ s).trans ?_) ?_
  · simpa [Fintype.card_prod] using width
  · intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact (sub i).sign (sign i)

end DeltaCircuit.BooleanComplexity.ModPrime
