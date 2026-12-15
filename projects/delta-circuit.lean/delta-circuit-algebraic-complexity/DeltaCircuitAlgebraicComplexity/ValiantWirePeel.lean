import DeltaCircuitAlgebraicComplexity.ValiantWireBlock

/-! Contract one column block and fix the matching row. The weight is shared
by all products, including those scheduled for a later contraction. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Peel
open Finset
open scoped Classical

variable {K Q I J : Type} [Field K] [Fintype Q] [Fintype I]

/-- An unforced coordinate gives a normalized functional. This argument
also works when the field is too small for a generic choice. -/
theorem functional (u : I → Q → K) (small : Fintype.card I < Fintype.card Q) :
    ∃ a : Q, ∃ f : Q → K, f a = 1 ∧ ∀ i, ∑ t, f t * u i t = 0 := by
  have miss : ∃ a, ¬ Slices.forced u a := by
    by_contra! all
    have h := Slices.forced_count u
    rw [filter_true_of_mem (fun a _ => all a),card_univ] at h
    omega
  obtain ⟨a,h⟩ := miss
  unfold Slices.forced at h
  push Not at h
  obtain ⟨f,hf,ne⟩ := h
  refine ⟨a,fun t => (f a)⁻¹ * f t,inv_mul_cancel₀ ne,fun i => ?_⟩
  simp_rw [mul_assoc,← mul_sum]
  rw [show (∑ t, f t * u i t) = 0 by simpa only [mul_comm] using hf i,mul_zero]

/-- Only coordinates still in S may affect a factor. -/
def Local (S : Finset J) (P R : J → Prop) (u : (J → Q) → (J → Q) → K) : Prop :=
  ∀ x y x' y' : J → Q, (∀ k ∈ S, P k → x k = x' k) →
    (∀ k ∈ S, R k → y k = y' k) → u x y = u x' y'

def delta (K : Type) [Field K] (S : Finset J) (x y : J → Q) : K :=
  if ∀ k ∈ S, x k = y k then 1 else 0

def step (j : J) (a : Q) (f : Q → K) (u : (J → Q) → (J → Q) → K)
    (x y : J → Q) : K :=
  ∑ t, f t * u (Function.update x j a) (Function.update y j t)

variable {S : Finset J} {P R : J → Prop} {u v : (J → Q) → (J → Q) → K}
  {j : J} {a : Q} {f : Q → K}

theorem step_delta (mem : j ∈ S) (norm : f a = 1) (x y : J → Q) :
    step j a f (delta K S) x y = delta K (S.erase j) x y := by
  have test (t : Q) :
      (∀ k ∈ S, Function.update x j a k = Function.update y j t k) ↔
        t = a ∧ ∀ k ∈ S.erase j, x k = y k := by
    constructor
    · intro e
      refine ⟨by simpa using (e j mem).symm,fun k hk => ?_⟩
      obtain ⟨ne,sub⟩ := mem_erase.mp hk
      simpa [ne] using e k sub
    · rintro ⟨rfl,h⟩ k hk
      by_cases ne : k = j
      · simp [ne]
      · simpa [ne] using h k (mem_erase.mpr ⟨ne,hk⟩)
  unfold step delta
  simp only [test]
  rw [sum_eq_single a]
  · rw [norm,one_mul]
    simp only [true_and]
  · intro b _ ne
    simp [ne]
  · simp

omit [Fintype Q] [Field K] in
theorem Local.fix (h : Local S P R u) (j : J) (a t : Q) :
    Local (S.erase j) P R (fun x y => u (Function.update x j a) (Function.update y j t)) := by
  intro x y x' y' hx hy
  apply h <;> intro k mem ok <;> by_cases ne : k = j
  · simp [ne]
  · simpa [ne] using hx k (mem_erase.mpr ⟨ne,mem⟩) ok
  · simp [ne]
  · simpa [ne] using hy k (mem_erase.mpr ⟨ne,mem⟩) ok

theorem Local.sum (h : Local S P R u) (j : J) (a : Q) (f : Q → K) :
    Local (S.erase j) P R (step j a f u) := by
  intro x y x' y' hx hy
  exact sum_congr rfl fun t _ => congrArg (f t * ·) (h.fix j a t x y x' y' hx hy)

omit [Fintype Q] [Field K] in
theorem Local.const (h : Local S P R u) (off : ¬ R j) (x y : J → Q) (a t : Q) :
    u x (Function.update y j t) = u x (Function.update y j a) := by
  refine h _ _ _ _ (fun _ _ _ => rfl) ?_
  intro k _ seen
  have ne : k ≠ j := fun e => off (e ▸ seen)
  simp [ne]

/-- If a whole column block goes to one side, contraction has no rank cost. -/
theorem step_product (hu : Local S P R u) (hv : Local S (fun _ => True) (fun k => ¬ R k) v)
    (j : J) (a : Q) (f : Q → K) :
    ∃ U V, Local (S.erase j) P R U ∧ Local (S.erase j) (fun _ => True) (fun k => ¬ R k) V ∧
      ∀ x y, step j a f (fun x y => u x y * v x y) x y = U x y * V x y := by
  by_cases hr : R j
  · refine ⟨_,_,hu.sum j a f,hv.fix j a a,fun x y => ?_⟩
    unfold step
    rw [sum_mul]
    apply sum_congr rfl
    intro t _
    dsimp only
    rw [hv.const (not_not.mpr hr) _ y a t,mul_assoc]
  · refine ⟨_,_,hu.fix j a a,hv.sum j a f,fun x y => ?_⟩
    unfold step
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    dsimp only
    rw [hu.const hr _ y a t,mul_left_comm]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Peel
