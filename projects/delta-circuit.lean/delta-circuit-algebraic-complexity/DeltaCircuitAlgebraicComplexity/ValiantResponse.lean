import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A finite translation can vanish on a hard polynomial. Pair its variables with
independent linear probes, then multiply two disjoint copies. Every nonzero
translation of this one polynomial admits a projection back to the source.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial

variable {K σ τ : Type} [Field K]

abbrev Pair (σ : Type) := Sum σ σ

/-- Changes are finite translations, not first formal derivatives. -/
def response (p : MvPolynomial σ K) (v : σ → K) : MvPolynomial σ K :=
  bind₁ (fun i => X i + C (v i)) p - p

def pairMap {A : Type} (x y : σ → A) : Pair σ → A := Sum.elim x y

def probe [Fintype σ] (p : MvPolynomial σ K) : MvPolynomial (Pair σ) K :=
  rename Sum.inl p + ∑ i : σ, X (Sum.inl i) * X (Sum.inr i)

def double (q : MvPolynomial σ K) : MvPolynomial (Pair σ) K :=
  rename Sum.inl q * rename Sum.inr q

theorem probe_eval [Fintype σ] (p : MvPolynomial σ K) (x y : σ → K) :
    eval (pairMap x y) (probe p) = eval x p + ∑ i, x i * y i := by
  simp [probe, eval_rename, Function.comp_def, pairMap]

/-- A zero of the probe and its translate can be distinguished even over F₂. -/
theorem probe_crossing [Fintype σ] (p : MvPolynomial σ K)
    (hp : eval (0 : σ → K) p = 0) (v : Pair σ → K) (hv : v ≠ 0) :
    ∃ s, eval s (probe p) = 0 ∧ eval (s - v) (probe p) ≠ 0 := by
  classical
  let x : σ → K := fun i => v (.inl i)
  let y : σ → K := fun i => v (.inr i)
  have sub (a b : σ → K) : pairMap a b - v = pairMap (a - x) (b - y) := by
    funext i
    cases i <;> rfl
  by_cases hx : x = 0
  · have hy : ∃ i, y i ≠ 0 := by
      by_contra! h
      apply hv
      funext i
      cases i with
      | inl i => exact congrFun hx i
      | inr i => exact h i
    obtain ⟨i, hi⟩ := hy
    let a : σ → K := fun j => if i = j then 1 else 0
    let b : σ → K := fun _ => -eval a p
    refine ⟨pairMap a b, ?_, ?_⟩
    · rw [probe_eval]
      simp [a, b, ite_mul]
    · rw [sub, hx, sub_zero, probe_eval]
      simpa [a, b, ite_mul, sub_eq_add_neg, ← add_assoc] using hi
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    let a : σ → K := fun j => if i = j then 1 else 0
    have zero (b : σ → K) : eval (pairMap 0 b) (probe p) = 0 := by
      rw [probe_eval, hp]
      simp
    by_cases h : eval (-x) p = 0
    · refine ⟨pairMap 0 (a + y), zero _, ?_⟩
      rw [sub, zero_sub, add_sub_cancel_right, probe_eval, h]
      simpa [a, mul_ite] using hi
    · exact ⟨pairMap 0 y, zero _, by simpa [sub, probe_eval] using h⟩

/-- Substitution by a scalar vector commutes with passing to a larger ring. -/
theorem bind_scalar (p : MvPolynomial σ K) (s : σ → K) :
    bind₁ (fun i => C (s i) : σ → MvPolynomial τ K) p = C (eval s p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ih jh => simp [ih, jh]
  | mul_X p i ih => simp [ih]

theorem recover_left (q : MvPolynomial σ K) (v : Pair σ → K)
    (s : σ → K) (hs : eval s q = 0) :
    bind₁ (pairMap (fun i => C (s i - v (.inl i))) X) (response (double q) v) =
      C (-eval (s - (v ∘ Sum.inl)) q) * q := by
  unfold response double
  rw [map_sub, map_mul, map_mul, map_mul]
  simp only [bind₁_bind₁, bind₁_rename,
    Function.comp_def, pairMap, Sum.elim_inl, Sum.elim_inr, map_add,
    bind₁_X_right, bind₁_C_right, ← C.map_add, sub_add_cancel]
  rw [bind_scalar, hs, C_0, zero_mul, zero_sub, bind₁_X_left]
  rw [bind_scalar]
  simp [Pi.sub_def]

theorem recover_right (q : MvPolynomial σ K) (v : Pair σ → K)
    (s : σ → K) (hs : eval s q = 0) :
    bind₁ (pairMap X (fun i => C (s i - v (.inr i)))) (response (double q) v) =
      C (-eval (s - (v ∘ Sum.inr)) q) * q := by
  unfold response double
  rw [map_sub, map_mul, map_mul, map_mul]
  simp only [bind₁_bind₁, bind₁_rename,
    Function.comp_def, pairMap, Sum.elim_inl, Sum.elim_inr, map_add,
    bind₁_X_right, bind₁_C_right, ← C.map_add, sub_add_cancel]
  rw [bind_scalar, hs, C_0, mul_zero, zero_sub, bind₁_X_left]
  rw [bind_scalar]
  simp [Pi.sub_def, mul_comm]

/-- A simple projection cannot hide an expensive substitution. -/
def Simple (u : σ → MvPolynomial τ K) : Prop :=
  ∀ i, (∃ c, u i = C c) ∨ (∃ j, u i = X j)

theorem probe_restore [Fintype σ] (p : MvPolynomial σ K) :
    bind₁ (pairMap X (fun _ => 0)) (probe p) = p := by
  simp [probe, bind₁_rename, Function.comp_def, pairMap, bind₁_X_left]

theorem every_response_projects [Fintype σ] (p : MvPolynomial σ K)
    (hp : eval (0 : σ → K) p = 0) (v : Pair (Pair σ) → K) (hv : v ≠ 0) :
    ∃ (u : Pair (Pair σ) → MvPolynomial σ K) (c : K), Simple u ∧ c ≠ 0 ∧
      bind₁ u (response (double (probe p)) v) = C c * p := by
  let r : Pair σ → MvPolynomial σ K := pairMap X (fun _ => 0)
  have hr : Simple r := by
    rintro (i | i)
    · exact .inr ⟨i, rfl⟩
    · exact .inl ⟨0, by simp [r, pairMap]⟩
  have finish (g : Pair (Pair σ) → MvPolynomial (Pair σ) K) (hg : Simple g)
      (c : K) (hc : c ≠ 0) (he : bind₁ g (response (double (probe p)) v) = C c * probe p) :
      ∃ (u : Pair (Pair σ) → MvPolynomial σ K) (a : K), Simple u ∧ a ≠ 0 ∧
        bind₁ u (response (double (probe p)) v) = C a * p := by
    refine ⟨fun i => bind₁ r (g i), c, ?_, hc, ?_⟩
    · intro i
      dsimp only
      rcases hg i with ⟨a, ha⟩ | ⟨j, hj⟩
      · exact .inl ⟨a, by rw [ha, bind₁_C_right]⟩
      · rw [hj, bind₁_X_right]
        exact hr j
    · rw [← bind₁_bind₁, he, map_mul, bind₁_C_right, show bind₁ r (probe p) = p from probe_restore p]
  by_cases h : v ∘ Sum.inl = 0
  · have hn : v ∘ Sum.inr ≠ 0 := by
      intro e
      apply hv
      funext i
      cases i with
      | inl j => exact congrFun h j
      | inr j => exact congrFun e j
    obtain ⟨s, hs, nz⟩ := probe_crossing p hp _ hn
    refine finish _ ?_ _ (neg_ne_zero.mpr nz) (recover_right _ _ _ hs)
    rintro (i | i)
    · exact .inr ⟨i, rfl⟩
    · exact .inl ⟨_, rfl⟩
  · obtain ⟨s, hs, nz⟩ := probe_crossing p hp _ h
    refine finish _ ?_ _ (neg_ne_zero.mpr nz) (recover_left _ _ _ hs)
    rintro (i | i)
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨i, rfl⟩

end DeltaCircuit.AlgebraicComplexity.Valiant
