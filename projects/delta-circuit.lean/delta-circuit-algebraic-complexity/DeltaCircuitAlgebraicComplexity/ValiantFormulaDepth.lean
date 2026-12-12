import DeltaCircuitAlgebraicComplexity.ValiantFormulaSplit
import DeltaCircuitAlgebraicComplexity.ValiantPathResponse
import Mathlib.Data.Nat.Log

/-! Binary arithmetic depth, with padding allowed at a leaf. Two rounds
of affine response splitting suffice to halve the size budget. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant

variable {K σ : Type} [Field K]

inductive Depth : MvPolynomial σ K → ℕ → Prop where
  | leaf {p h} (a : Atom p) : Depth p h
  | add {p q h} : Depth p h → Depth q h → Depth (p+q) (h+1)
  | sub {p q h} : Depth p h → Depth q h → Depth (p-q) (h+1)
  | mul {p q h} : Depth p h → Depth q h → Depth (p*q) (h+1)

variable {p : MvPolynomial σ K} {h b : ℕ}

theorem Depth.raise (t : Depth p h) : Depth p (h+1) := by
  induction t with
  | leaf a => exact .leaf a
  | add _ _ l r => exact .add l r
  | sub _ _ l r => exact .sub l r
  | mul _ _ l r => exact .mul l r

theorem Depth.size (t : Depth p h) : ∃ j, Tree p j ∧ j < 2^h := by
  induction t with
  | leaf a => exact ⟨_, .leaf a, Nat.pow_pos (by decide)⟩
  | add _ _ l r =>
    obtain ⟨_, tl, hl⟩ := l
    obtain ⟨_, tr, hr⟩ := r
    exact ⟨_, tl.add tr, by rw [pow_succ]; omega⟩
  | sub _ _ l r =>
    obtain ⟨_, tl, hl⟩ := l
    obtain ⟨_, tr, hr⟩ := r
    exact ⟨_, tl.sub tr, by rw [pow_succ]; omega⟩
  | mul _ _ l r =>
    obtain ⟨_, tl, hl⟩ := l
    obtain ⟨_, tr, hr⟩ := r
    exact ⟨_, tl.mul tr, by rw [pow_succ]; omega⟩

private def Covers (σ K : Type) [Field K] (b h : ℕ) : Prop :=
  ∀ ⦃p : MvPolynomial σ K⦄ ⦃n⦄, Tree p n → n ≤ b → Depth p h

private theorem grow (base : Covers σ K b h) : Covers σ K ((3*b+1)/2) (h+2) := by
  intro p n t le
  by_cases small : n ≤ b
  · exact (base t small).raise.raise
  obtain ⟨g,a,c,j,r,tg,ta,tc,lo,hi,jn,hr,eq⟩ :=
    t.split (m := n-b) (by omega) (by omega)
  rw [eq]
  exact .add (base tc (by omega)).raise (.mul (base ta (by omega)) (base tg (by omega)))

private theorem cover_pow (σ K : Type) [Field K] (t : ℕ) : Covers σ K (2^t) (4*t+1) := by
  induction t with
  | zero =>
    intro p n tr le
    have atom {q : MvPolynomial σ K} {i} (e : Tree q i) (z : i = 0) : Depth q 0 := by
      subst i
      cases e with
      | leaf a => exact .leaf a
    rw [pow_zero] at le
    cases tr with
    | leaf a => exact .leaf a
    | add l r => exact .add (atom l (by omega)) (atom r (by omega))
    | sub l r => exact .sub (atom l (by omega)) (atom r (by omega))
    | mul l r => exact .mul (atom l (by omega)) (atom r (by omega))
  | succ t ih =>
    intro p n tr le
    rw [pow_succ] at le
    rw [show 4*(t+1)+1 = 4*t+1+2+2 by omega]
    exact grow (grow ih) tr (by omega)

theorem Formula.balance {t : ℕ} (small : Formula p b) (bound : b ≤ 2^t) :
    Depth p (4*t+1) := by
  obtain ⟨_, tr, le⟩ := small
  exact cover_pow σ K t tr (le.trans bound)

def LogDepth (p : Family K) : Prop :=
  ∃ a d : ℕ, ∀ t n : ℕ, n+1 ≤ 2^t → Depth (p.poly n) (a+d*t)

theorem vf_iff_logDepth (p : Family K) : p ∈ VF K ↔ Admissible p ∧ LogDepth p := by
  constructor
  · rintro ⟨adm, a, d, h⟩
    refine ⟨adm, 4*a+1, 4*d, fun t n le => ?_⟩
    rw [show 4*a+1+4*d*t = 4*(a+t*d)+1 by
      rw [Nat.mul_add, Nat.mul_assoc 4 d, Nat.mul_comm d t]; omega]
    apply (h n).balance
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left le _)
  · rintro ⟨adm, a, d, h⟩
    refine ⟨adm, 2^(a+d), d, fun n => ?_⟩
    let t := Nat.log 2 (n+1)
    have lo : 2^t ≤ n+1 := Nat.pow_log_le_self _ (by omega)
    have hi : n+1 ≤ 2^(t+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
    obtain ⟨j, tr, le⟩ := (h _ n hi).size
    refine ⟨j, tr, le.le.trans ?_⟩
    rw [show a+d*(t+1) = a+d+t*d by rw [Nat.mul_succ, Nat.mul_comm d t]; omega,
      pow_add, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo _)

theorem Path.separation_iff_depth (K : Type) [Field K] :
    VF K ⊂ VBP K ↔ ∀ a d : ℕ, ∃ t n : ℕ, n+1 ≤ 2^t ∧
      ¬ Depth (Path.universal K n) (a+d*t) := by
  rw [Path.separation_iff, vf_iff_logDepth, and_iff_right (Path.family_in_vbp K).1]
  unfold LogDepth
  push Not
  rfl

end DeltaCircuit.AlgebraicComplexity.Valiant
