import DeltaCircuitAlgebraicComplexity.NisanProduct

namespace DeltaCircuit.AlgebraicComplexity.Nisan

variable {σ K : Type} [Field K] [DecidableEq σ]

/-- Two distinguished variables suffice, even in a growing alphabet. -/
def pal (e : Bool → σ) : Nat → Series σ K
  | 0 => scalar 1
  | n+1 => wrap (e false) (pal e n) + wrap (e true) (pal e n)

theorem pal_homogeneous (e : Bool → σ) (n : Nat) (w : List σ)
    (wrong : w.length ≠ 2*n) : (pal e n : Series σ K) w = 0 := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => simp at wrong
    | cons => rfl
  | succ n ih =>
    rw [pal, Pi.add_apply]
    cases w with
    | nil => rw [wrap_short _ _ _ (by simp), wrap_short _ _ _ (by simp), zero_add]
    | cons x xs =>
      cases xs using List.reverseRecOn with
      | nil => rw [wrap_short _ _ _ (by simp), wrap_short _ _ _ (by simp), zero_add]
      | append_singleton w y =>
        have h : w.length ≠ 2*n := by simp at wrong; omega
        rw [wrap_eval, wrap_eval, ih w h]
        simp

def word (e : Bool → σ) {n : Nat} (x : Fin n → Bool) := List.ofFn (e ∘ x)

@[simp] theorem word_length (e : Bool → σ) {n : Nat} (x : Fin n → Bool) :
    (word e x).length = n := by simp [word]

theorem word_cons (e : Bool → σ) {n : Nat} (x : Fin (n+1) → Bool) :
    word e x = e (x 0) :: word e (fun i : Fin n => x i.succ) := List.ofFn_succ

theorem pal_response (e : Bool → σ) (inj : Function.Injective e) (n : Nat)
    (x y : Fin n → Bool) :
    (pal e n : Series σ K) (word e x ++ (word e y).reverse) = if x = y then 1 else 0 := by
  induction n with
  | zero =>
    rw [ite_eq_left (Subsingleton.elim x y)]
    rfl
  | succ n ih =>
    have same : x = y ↔ x 0 = y 0 ∧
        (fun i : Fin n => x i.succ) = (fun i : Fin n => y i.succ) := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨h, tail⟩
        funext i
        exact Fin.cases h (fun j => congrFun tail j) i
    rw [pal, Pi.add_apply, word_cons e x, word_cons e y, List.reverse_cons,
      List.cons_append, ← List.append_assoc, wrap_eval, wrap_eval, ih]
    cases hx : x 0 <;> cases hy : y 0 <;> simp [inj.eq_iff, same, hx, hy]

theorem pal_matrix (e : Bool → σ) (inj : Function.Injective e) (n : Nat) :
    sliceMatrix (pal e n : Series σ K) (word e (n := n))
      (fun y : Fin n → Bool => (word e y).reverse) = 1 := by
  ext x y
  exact (pal_response e inj n x y).trans Matrix.one_apply.symm

/-- Agreement is needed only on degree 2n. The proof is independent
of the number and widths of the other layers. -/
theorem layered_pal_width (A : Layered σ K) (e : Bool → σ) (inj : Function.Injective e)
    (n : Nat) (computes : ∀ w : List σ, w.length = 2*n → A.coeff w = pal e n w) :
    2 ^ n ≤ A.width n := by
  let u := word e (n := n)
  let v := fun y : Fin n → Bool => (word e y).reverse
  have eq : sliceMatrix A.coeff u v = sliceMatrix (pal e n : Series σ K) u v := by
    ext x y
    exact computes _ (by simp [u, v]; omega)
  have h := A.rank_le_width n u v (word_length e)
  rw [eq, pal_matrix e inj n, Matrix.rank_one, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at h
  exact h

end DeltaCircuit.AlgebraicComplexity.Nisan
