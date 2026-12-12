import DeltaCircuitBooleanComplexity.ModPrimeCounting
import DeltaCircuitBooleanComplexity.Ac0Asymptotic

namespace DeltaCircuit.BooleanComplexity.ModPrime

open MvPolynomial

/-- The index type is the set of input ports, not the set of distinct wires. -/
inductive Rule (ι : Type) where
  | disj (sign : ι → Bool) (invert : Bool)
  | modular (invert : Bool)

variable {p t D : Nat} {ι σ : Type} [Fintype ι]

def Rule.value (r : Rule ι) (p : Nat) (b : ι → Bool) : Bool :=
  match r with
  | .disj sign invert => anyPort (fun i => b i != sign i) != invert
  | .modular invert => modGate p b != invert

abbrev Site (c : BoolCircuit) := Fin c.nodes.length
abbrev Port (c : BoolCircuit) (i : Site c) := Fin (c.nodes.get i).sources.length
abbrev source (c : BoolCircuit) (i : Site c) := (c.nodes.get i).sources.get

/-- The classification only depends on the circuit, never on inputs or coins. -/
structure Basis (p : Nat) (c : BoolCircuit) where
  rule : ∀ i : Site c, Rule (Port c i)
  sound : ∀ (i : Site c) (a : Nat → Bool),
    (c.nodes.get i).evaluate a = (rule i).value p (fun k => a (source c i k))

def InAC0Mod (p : Nat) := InConstantDepth (fun c => Nonempty (Basis p c))

theorem anyPort_iff (b : ι → Bool) : anyPort b = true ↔ ∃ i, b i = true := by
  exact decide_eq_true_iff

theorem basis_of_deMorgan (p : Nat) (c : BoolCircuit) (h : DeMorganCircuit c) :
    Nonempty (Basis p c) := by
  unfold DeMorganCircuit DeMorganNode at h
  choose sign invert eq using h
  refine ⟨⟨fun i => .disj (fun k => sign i (source c i k)) (invert i), ?_⟩⟩
  intro i a
  rw [eq]
  have same : (c.nodes.get i).sources.any (fun j => a j != sign i j) =
      anyPort (fun k => a (source c i k) != sign i (source c i k)) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, anyPort_iff]
    constructor
    · rintro ⟨j, hj, hj'⟩
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hj
      exact ⟨k, hj'⟩
    · rintro ⟨k, hk⟩
      exact ⟨source c i k, List.get_mem .., hk⟩
  rw [same]
  rfl

theorem ac0_subset_ac0_mod (p : Nat) {f : ∀ n, BooleanFn n} (h : InAC0 f) :
    InAC0Mod p f := by
  obtain ⟨r, a, k, N, family⟩ := h
  refine ⟨r, a, k, N, fun n hn => ?_⟩
  obtain ⟨c, inputs, gates, rest⟩ := family n hn
  exact ⟨c, inputs, basis_of_deMorgan p c gates, rest⟩

variable [Fact p.Prime]

noncomputable def Rule.poly (r : Rule ι) (A : Seed p t ι) (P : ι → Poly p σ) :
    Poly p σ :=
  match r with
  | .disj sign invert => signedOr A P sign invert
  | .modular invert => signedPoly invert (modPoly P)

def Rule.bad (r : Rule ι) (b : ι → Bool) (A : Seed p t ι) : Prop :=
  match r with
  | .disj sign _ => Miss (fun i => b i != sign i) A
  | .modular _ => False

instance (r : Rule ι) (b : ι → Bool) (A : Seed p t ι) : Decidable (r.bad b A) := by
  cases r <;> unfold Rule.bad <;> infer_instance

theorem Rule.bad_bound [DecidableEq ι] (r : Rule ι) (b : ι → Bool) :
    Fintype.card {A : Seed p t ι // r.bad b A} * p ^ t ≤ Fintype.card (Seed p t ι) := by
  cases r with
  | disj sign _ => exact miss_bound p t (fun i => b i != sign i)
  | modular invert =>
    have empty : IsEmpty {A : Seed p t ι // (Rule.modular invert).bad b A} :=
      ⟨fun z => z.property⟩
    rw [Fintype.card_eq_zero, Nat.zero_mul]
    exact Nat.zero_le _

theorem Rule.degree (r : Rule ι) (A : Seed p t ι) (P : ι → Poly p σ)
    (ht : 1 ≤ t) (bound : ∀ i, (P i).totalDegree ≤ D) :
    (r.poly A P).totalDegree ≤ t * (p - 1) * D := by
  rw [Nat.mul_assoc]
  cases r with
  | disj sign invert => exact signedOr_degree A P sign invert bound
  | modular invert =>
    exact (signedPoly_degree invert (modPoly P)).trans
      ((modPoly_degree P bound).trans (Nat.le_mul_of_pos_left _ ht))

theorem Rule.correct (r : Rule ι) (A : Seed p t ι) (P : ι → Poly p σ)
    (x : σ → ZMod p) (b : ι → Bool)
    (inputs : ∀ k, eval x (P k) = bit p (b k)) (good : ¬ r.bad b A) :
    eval x (r.poly A P) = bit p (r.value p b) := by
  cases r with
  | disj sign invert => exact signedOr_correct A P sign invert x b inputs good
  | modular invert => exact signedPoly_eval invert _ _ _ (modPoly_correct P x b inputs)

end DeltaCircuit.BooleanComplexity.ModPrime
