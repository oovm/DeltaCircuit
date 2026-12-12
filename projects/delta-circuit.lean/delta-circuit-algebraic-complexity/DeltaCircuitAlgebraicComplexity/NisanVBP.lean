import DeltaCircuitAlgebraicComplexity.NisanAffine

/-! Nisan's separation over an arbitrary field. Families may have a growing
alphabet; variable count, degree and implementation cost have polynomial bounds.
The branch model charges vertices and expanded affine labels. -/

namespace DeltaCircuit.AlgebraicComplexity.Nisan

variable {σ : Nat → Type} {K : Type} [Field K]
  [∀ n, Fintype (σ n)] [∀ n, DecidableEq (σ n)]

abbrev Family (σ : Nat → Type) (K : Type) := ∀ n, Series (σ n) K

def PolyVariables (σ : Nat → Type) [∀ n, Fintype (σ n)] : Prop :=
  ∃ a k : Nat, ∀ n, Fintype.card (σ n) ≤ a * (n+1)^k

def PolyDegree (P : Family σ K) : Prop :=
  ∃ a k : Nat, ∀ n (w : List (σ n)), a * (n+1)^k < w.length → P n w = 0

def InVBP (P : Family σ K) : Prop :=
  PolyVariables σ ∧ PolyDegree P ∧ ∃ a k : Nat, ∀ n, HasABP (P n) (a * (n+1)^k)

def InVP (P : Family σ K) : Prop :=
  PolyVariables σ ∧ PolyDegree P ∧ ∃ a k : Nat, ∀ n, HasCircuit (P n) (a * (n+1)^k)

theorem vbp_subset_vp {P : Family σ K} (h : InVBP P) : InVP P := by
  obtain ⟨vars, deg, a, k, run⟩ := h
  refine ⟨vars, deg, 3*a, k, fun n => ?_⟩
  rw [Nat.mul_assoc]
  exact (run n).toBranch.toCircuit

/-- An explicit counterexample length for each polynomial budget. -/
theorem exponential_gap (a k : Nat) : ∃ n : Nat, 3 * (a * (n+1)^k) + 1 < 2^n := by
  let t := 3*a + 3*k + 3
  let n := 2^(t+t)
  have hn : 0 < n := Nat.pow_pos (by decide)
  have small : 3*a + 1 + (1+(t+t))*k < n := by
    have big : 1+3*k ≤ t := by unfold t; omega
    calc
      _ ≤ t + (t*3)*k :=
        Nat.add_le_add (by unfold t; omega) (Nat.mul_le_mul_right _ (by unfold t; omega))
      _ = t * (1+3*k) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      _ ≤ t*t := Nat.mul_le_mul_left _ big
      _ < n := by
        unfold n
        rw [pow_add]
        exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_two_pow_self Nat.lt_two_pow_self
  refine ⟨n, ?_⟩
  have le : n+1 ≤ 2^(1+(t+t)) := by rw [pow_add, pow_one]; change n+1 ≤ 2*n; omega
  calc
    _ ≤ (3*a+1) * (n+1)^k := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      exact Nat.add_le_add_left (Nat.one_le_pow _ _ (Nat.succ_pos _)) _
    _ ≤ 2^(3*a+1) * (2^(1+(t+t)))^k :=
      Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left le _)
    _ = 2^(3*a+1 + (1+(t+t))*k) := by rw [pow_add 2 (3*a+1), pow_mul]
    _ < 2^n := Nat.pow_lt_pow_right (by decide) small

def palFamily (K : Type) [Field K] (e : ∀ n, Bool → σ n) : Family σ K :=
  fun n => pal (e n) n

theorem pal_in_vp (vars : PolyVariables σ) (e : ∀ n, Bool → σ n) :
    InVP (palFamily K e) := by
  refine ⟨vars, ⟨2, 1, fun n w h => ?_⟩, 5, 1, fun n => ?_⟩
  · rw [pow_one] at h
    exact pal_homogeneous (e n) n w (by omega)
  · obtain ⟨S, run, _, out⟩ := pal_run (K := K) (e n) n
    exact ⟨S, _, run, out, by rw [pow_one]; omega⟩

theorem pal_not_in_vbp (e : ∀ n, Bool → σ n) (inj : ∀ n, Function.Injective (e n)) :
    ¬ InVBP (palFamily K e) := by
  rintro ⟨_, _, a, k, prog⟩
  obtain ⟨n, gap⟩ := exponential_gap a k
  exact gap.not_ge (pal_abp_lower (e n) (inj n) n (prog n))

theorem vbp_strict_subset_vp (vars : PolyVariables σ)
    (e : ∀ n, Bool → σ n) (inj : ∀ n, Function.Injective (e n)) :
    {P : Family σ K | InVBP P} ⊂ {P : Family σ K | InVP P} := by
  refine ⟨fun _ h => vbp_subset_vp h, fun back => ?_⟩
  exact pal_not_in_vbp (K := K) e inj (back (a := palFamily K e) (pal_in_vp vars e))

/-- The usual growing alphabet, with the first two variables distinguished. -/
theorem nisan_separation (K : Type) [Field K] :
    {P : Family (fun n => Fin (n+2)) K | InVBP P} ⊂
      {P : Family (fun n => Fin (n+2)) K | InVP P} := by
  let e : ∀ n, Bool → Fin (n+2) := fun _ b => ⟨if b then 1 else 0, by split <;> omega⟩
  refine vbp_strict_subset_vp ⟨2, 1, fun n => by rw [Fintype.card_fin, pow_one]; omega⟩ e ?_
  intro n x y eq
  have := congrArg Fin.val eq
  cases x <;> cases y <;> simp_all [e]

end DeltaCircuit.AlgebraicComplexity.Nisan
