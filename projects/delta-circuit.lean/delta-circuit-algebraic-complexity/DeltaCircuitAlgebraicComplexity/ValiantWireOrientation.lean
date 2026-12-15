import DeltaCircuitAlgebraicComplexity.ValiantWireProjection

/-! Orient wires once for the whole list. Each product may also exchange its factors. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K E I Q : Type} [Field K] [Fintype I] {w : ℕ}
  {c : I → Ends E Bool} {o : Ends E (Fin w)}

def orient (s : E → Bool) (z : Ends E Q) : Ends E Q :=
  (fun e => if s e then z.2 e else z.1 e, fun e => if s e then z.1 e else z.2 e)

theorem orient_twice (s : E → Bool) (z : Ends E Q) : orient s (orient s z) = z := by
  apply Prod.ext <;> funext e <;> cases h : s e <;> simp [orient,h]

theorem orient_splice (s : E → Bool) (a : Ends E Bool) (x y : Ends E Q) :
    orient s (splice (orient s a) x y) = splice a (orient s x) (orient s y) := by
  apply Prod.ext <;> funext e <;> cases h : s e <;> simp [orient,splice,h]

theorem Realizes.orient (h : Realizes K c o) (s : E → Bool) :
    Realizes K (Branch.orient s ∘ c) (Branch.orient s o) := by
  obtain ⟨u,v,eq⟩ := h
  refine ⟨fun i => u i ∘ Branch.orient s,fun i => v i ∘ Branch.orient s,fun z => ?_⟩
  simp only [Function.comp_apply,orient_splice,orient_twice,← eq]
  have same : (Branch.orient s z).1 = (Branch.orient s z).2 ↔ z.1 = z.2 := by
    rw [funext_iff,funext_iff]
    apply forall_congr'
    intro e
    cases he : s e <;> simp [Branch.orient,he]
    exact eq_comm
  simp only [agree,same]

/-- A crossed wire contributes +1 or -1. A wire with both ends on the same
side contributes zero even though a message must carry one of its ends. -/
def signAt (a : Ends E Bool) (rev : Bool) (e : E) : ℤ :=
  (if a.2 e = !rev then 1 else 0) - (if a.1 e = !rev then 1 else 0)

theorem sign_sum (S : Finset E) (a : Ends E Bool) (rev : Bool) :
    (∑ e ∈ S, signAt a rev e) + leaks S a rev = (S.card : ℤ) := by
  unfold leaks wrong
  rw [Nat.cast_add,← sum_boole,← sum_boole,show (S.card : ℤ) = ∑ _e ∈ S, (1 : ℤ) by simp,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  cases rev <;> cases h : a.1 e <;> cases k : a.2 e <;> simp [signAt,h,k]

theorem Realizes.saving (h : Realizes K c o) (S : Finset E) (s : E → Bool)
    (rev : I → Bool) {p : ℕ} (pos : 0 < w)
    (save : ∀ i, (p : ℤ) ≤ ∑ e ∈ S, signAt (Branch.orient s (c i)) (rev i) e) :
    w^p ≤ Fintype.card I := by
  have base := (h.orient s).projection S rev
  apply Nat.le_of_mul_le_mul_right _ (show 0 < w^S.card from pow_pos pos _)
  refine (Nat.mul_le_mul_left (w^p) base).trans ?_
  rw [mul_sum,← card_univ,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right pos
  have eq := sign_sum S (Branch.orient s (c i)) (rev i)
  have le := save i
  simp only [Function.comp_apply]
  omega

theorem unit_of_saving [Fintype E] (S : Finset E) (s : E → Bool)
    (rev : I → Bool) {p : ℕ} (pos : 0 < w)
    (save : ∀ i, (p : ℤ) ≤ ∑ e ∈ S, signAt (orient s (c i)) (rev i) e)
    (small : Fintype.card I < w^p) : (1 : Equations I E w) ∈ relations c o :=
  unit_iff_no_finite_solution.mpr fun _ _ _ h => (not_lt_of_ge (h.saving S s rev pos save)) small

/-- No common crossed wire is required. Only the directions on actual
crossings have to agree after the chosen wire and factor exchanges. -/
theorem Realizes.aligned [Fintype E] (h : Realizes K c o) (s : E → Bool)
    (rev : I → Bool) {m : ℕ} (pos : 0 < w) (wide : ∀ i, m ≤ crossings (c i))
    (ok : ∀ i e, (c i).1 e ≠ (c i).2 e → (Branch.orient s (c i)).1 e = rev i) :
    w^m ≤ Fintype.card I := by
  apply h.saving univ s rev pos
  intro i
  refine (Int.ofNat_le.mpr (wide i)).trans_eq ?_
  unfold crossings
  rw [← sum_boole]
  apply sum_congr rfl
  intro e _
  have good := ok i e
  cases hs : s e <;> cases hr : rev i <;> cases h₁ : (c i).1 e <;>
    cases h₂ : (c i).2 e <;> simp [signAt,Branch.orient,hs,hr,h₁,h₂] at good ⊢

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
