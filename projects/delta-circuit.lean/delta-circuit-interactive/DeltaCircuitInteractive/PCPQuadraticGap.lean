import DeltaCircuitInteractive.PCPQuadraticMasks

namespace DeltaCircuit.Interactive.PCP.Hadamard

open BLR Finset

variable {n m d : ℕ}

abbrev Masks (n m : ℕ) := Cube m × Cube n × Cube n

private theorem vanish {f : Cube n → Bool} (hf : Linear f)
    (h : ∀ i, f (unitMask i) = false) (x : Cube n) : f x = false :=
  congrFun (linear_ext hf (g := fun _ => false) (fun _ _ => rfl) h) x

private theorem first_weight {I J : Type} [Fintype I] [Fintype J] (f : I → Bool) :
    weight (fun p : I × J => f p.1) = weight f * Fintype.card J := by
  rw [weight_pair]
  unfold weight
  simp [mul_sum, mul_comm]

private theorem last_weight {I J : Type} [Fintype I] [Fintype J] (f : J → Bool) :
    weight (fun p : I × J => f p.2) = Fintype.card I * weight f := by
  rw [weight_pair]
  simp

namespace System

variable (S : System d n m) (g : Cube d → Bool)

def trial (s : Masks n m) : Trial d :=
  ⟨mix S.row s.1, mix S.variableAt s.2.1, mix S.variableAt s.2.2,
    S.tensor s.2.1 s.2.2, fun a b c e => (a != parity S.rhs s.1) || (e != (b && c))⟩

theorem trial_fault (s : Masks n m) :
    (S.trial s).fault g = (S.eqError g s.1 || S.prodError g s.2.1 s.2.2) := rfl

theorem valid_pass (lin : Linear g) (ok : S.Valid g) (s : Masks n m) :
    (S.trial s).fault g = false := by
  have e := vanish (S.eq_linear g lin) (fun i => by rw [S.eq_unit, ok.1]; simp) s.1
  have p := vanish (S.prod_left g lin s.2.2) (fun i =>
    vanish (S.prod_right g lin (unitMask i))
      (fun j => by rw [S.prod_unit, ok.2]; simp) s.2.2) s.2.1
  rw [trial_fault, e, p]
  rfl

theorem invalid_gap (lin : Linear g) (bad : ¬ S.Valid g) :
    Fintype.card (Masks n m) ≤ 4 * weight (fun s => (S.trial s).fault g) := by
  rw [Fintype.card_prod]
  by_cases eq : ∀ i, g (S.row i) = S.rhs i
  · have fail : ¬ ∀ i j, g (S.productAt i j) =
        (g (S.variableAt i) && g (S.variableAt j)) := fun h => bad ⟨eq,h⟩
    obtain ⟨i, hi⟩ := not_forall.mp fail
    obtain ⟨j, hj⟩ := not_forall.mp hi
    have hit : S.prodError g (unitMask i) (unitMask j) = true := by
      rw [prod_unit]; simpa using hj
    have h := bilinear_quarter (S.prod_left g lin) (S.prod_right g lin) _ _ hit
    refine (Nat.mul_le_mul_left _ h).trans ?_
    rw [Nat.mul_left_comm, ← last_weight]
    apply Nat.mul_le_mul_left
    exact weight_mono fun s hs => by simp only [trial_fault, hs, Bool.or_true]
  · obtain ⟨i, hi⟩ := not_forall.mp eq
    have hit : S.eqError g (unitMask i) = true := by rw [eq_unit]; simpa using hi
    rw [linear_half (S.eq_linear g lin) _ hit, Nat.mul_assoc, ← first_weight]
    refine Nat.mul_le_mul (by decide) (weight_mono ?_)
    intro s hs
    simp only [trial_fault, hs, Bool.true_or]

end System

end DeltaCircuit.Interactive.PCP.Hadamard
