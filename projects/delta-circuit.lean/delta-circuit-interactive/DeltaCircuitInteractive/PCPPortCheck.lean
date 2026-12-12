import DeltaCircuitInteractive.PCPMaskedSoundness

namespace DeltaCircuit.Interactive.PCP.Hadamard

open BLR Finset

variable {I : Type} {d : ℕ}

/-- A port asks the local code for one linear value using the same
random base as the seven-query check. -/
def portPass (T : I → Trial d) (f : Cube d → Bool) (v : Cube d) (b : Bool) (s : Seed I d) :=
  (seven d I).verifier.accept T s f && (delta f s.2.1 v == b)

variable (T : I → Trial d) (f : Cube d → Bool) (v : Cube d) (b : Bool)

theorem port_perfect (lin : Linear f) (ok : ∀ i, (T i).fault f = false) (s : Seed I d) :
    portPass T f v (f v) s = true := by
  rw [portPass, seven_perfect T f lin ok s, delta, lin]
  cases f s.2.1 <;> cases f v <;> rfl

variable [Fintype I]

def portReject : ℕ := ∑ s, if portPass T f v b s then 0 else 1

theorem seven_le_port : (seven d I).verifier.rejected T f ≤ portReject T f v b := by
  refine sum_le_sum fun s _ => ?_
  unfold portPass
  cases (seven d I).verifier.accept T s f <;> cases delta f s.2.1 v == b <;> decide

private theorem bad_pair {g : Cube d → Bool} (lin : Linear g) (ne : g v ≠ b) (z : Cube d) :
    1 ≤ bit (delta f z v != b) + Trial.err f g z + Trial.err f g (shift z v) := by
  by_cases h : f z = g z
  · by_cases h' : f (shift z v) = g (shift z v)
    · have e : delta f z v = g v := by
        rw [delta, h, h', lin]
        cases g z <;> cases g v <;> rfl
      simp [e, ne, bit, Trial.err, h, h']
    · simp [Trial.err, h']
  · simp [Trial.err, h]
    omega

theorem disagreement_bound {g : Cube d → Bool} (lin : Linear g) (ne : g v ≠ b) :
    Fintype.card (Cube d) ≤ weight (fun z => delta f z v != b) + 2 * distance f g := by
  have h := sum_le_sum (s := univ) fun z _ => bad_pair f v b lin ne z
  have row : ∑ z, Trial.err f g (shift z v) = distance f g :=
    Equiv.sum_comp (translate v) (Trial.err f g)
  have base : ∑ z, Trial.err f g z = distance f g := rfl
  rw [sum_add_distrib, sum_add_distrib, row, base] at h
  have one : (∑ _ : Cube d, (1 : ℕ)) = Fintype.card (Cube d) := by simp
  rw [one] at h
  simpa only [weight, two_mul, add_assoc] using h

theorem masked_le_port :
    Fintype.card I * (weight (fun z => delta f z v != b) * Fintype.card (Cube d)) ≤
      portReject T f v b := by
  let w := weight (fun z => delta f z v != b) * Fintype.card (Cube d)
  have const : (∑ _ : I, w) = Fintype.card I * w := by simp
  rw [portReject, Fintype.sum_prod_type, ← const]
  refine sum_le_sum fun i _ => ?_
  unfold w weight
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_le_sum fun z _ => ?_
  have row : (∑ _ : Cube d, bit (delta f z v != b)) =
      bit (delta f z v != b) * Fintype.card (Cube d) := by simp [mul_comm]
  rw [← row]
  refine sum_le_sum fun t _ => ?_
  change _ ≤ if ((seven d I).verifier.accept T (i,z,t) f && (delta f z v == b)) then 0 else 1
  cases (seven d I).verifier.accept T (i,z,t) f <;> cases delta f z v <;> cases b <;> decide

theorem port_sound {g : Cube d → Bool} (lin : Linear g)
    (close : Fintype.card (Cube d) * distance f g ≤ rejects f) (ne : g v ≠ b) :
    Fintype.card (Seed I d) ≤ 3 * portReject T f v b := by
  let M := Fintype.card I
  let N := Fintype.card (Cube d)
  let W := weight (fun z => delta f z v != b)
  have a : M * (N * distance f g) ≤ portReject T f v b :=
    (Nat.mul_le_mul_left _ close).trans ((blr_le T f).trans (seven_le_port T f v b))
  have h : N ≤ W + 2 * distance f g := disagreement_bound f v b lin ne
  have c : M * (W * N) ≤ portReject T f v b := masked_le_port T f v b
  calc
    _ = M * (N * N) := by rw [Fintype.card_prod, Fintype.card_prod]
    _ ≤ M * ((W + 2 * distance f g) * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
    _ = M * (W * N) + 2 * (M * (N * distance f g)) := by ring
    _ ≤ _ := by omega

end DeltaCircuit.Interactive.PCP.Hadamard
