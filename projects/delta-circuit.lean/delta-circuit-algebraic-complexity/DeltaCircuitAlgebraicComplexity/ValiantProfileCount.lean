import DeltaCircuitAlgebraicComplexity.ValiantResponseTable

/-! A bound on the number of profiles, not the number of fully expanded
terms. A split into a and b slots supplies 2ab bits of slack in the
quadratic exponent. This avoids counting permutations of the leaves. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Mixed

variable {I A B C : Type}

private theorem batch (s : List A) (f : A → List B) (b : ℕ)
    (le : ∀ a ∈ s, (f a).length ≤ b) : (s.flatMap f).length ≤ s.length*b := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun i hi => le i (List.mem_cons_of_mem _ hi)))
      (le a List.mem_cons_self)

private theorem pair_bound (s : List A) (t : List B) (f : A → B → C) :
    (pairs s t f).length ≤ s.length * t.length :=
  batch s _ t.length (fun _ _ => by simp)

def cap (h d : ℕ) := 2^(d*d) * (h+1)^(d-1)

private theorem slack {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a*a+b*b ≤ (a+b)*(a+b)-(a+b) := by
  have h₁ : a ≤ a*b := Nat.le_mul_of_pos_right _ hb
  have h₂ : b ≤ b*a := Nat.le_mul_of_pos_right _ ha
  simp only [Nat.add_mul, Nat.mul_add]
  omega

private theorem children_cap {a b d h k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (eq : a+b = d) (le : k ≤ h) :
    cap k a * cap k b ≤ 2^(d*d-d) * (h+1)^(d-2) := by
  subst d
  unfold cap
  rw [Nat.mul_mul_mul_comm, ← pow_add, ← pow_add,
    show a-1+(b-1) = a+b-2 by omega]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (slack ha hb))
    (Nat.pow_le_pow_left (by omega) _)

private theorem level_cap {h d : ℕ} (hd : 2 ≤ d) :
    h * (2^d * (2^(d*d-d) * (h+1)^(d-2))) ≤ cap h d := by
  have sq : d ≤ d*d := Nat.le_mul_of_pos_left _ (by omega)
  refine (Nat.mul_le_mul_right _ (Nat.le_succ h)).trans ?_
  unfold cap
  rw [← Nat.mul_assoc (2^d), ← pow_add, Nat.add_sub_of_le sq,
    Nat.mul_left_comm, ← pow_succ', show d-2+1 = d-1 by omega]

theorem shape_count (h : ℕ) (l : List I) :
    (shapes h l).length ≤ cap h l.length := by
  induction h using Nat.strong_induction_on generalizing l with
  | ind h ih =>
    match l with
    | [] => simp [shapes]
    | [i] => simp [shapes, cap]
    | i::k::is =>
      cases h with
      | zero => simp [shapes]
      | succ h =>
        let l := i::k::is
        let d := l.length
        let b := 2^(d*d-d) * (h+1+1)^(d-2)
        have step (j : ℕ) (_hj : j ∈ List.range (h+1)) :
            ((forks l).flatMap fun z =>
              pairs (shapes (h-j) z.1) (shapes (h-j) z.2) (Profile.node j)).length ≤ 2^d * b := by
          refine (batch _ _ b ?_).trans (Nat.mul_le_mul_right _ ?_)
          · intro z hz
            obtain ⟨a,c,e⟩ := fork_size l z hz
            exact (pair_bound _ _ _).trans ((Nat.mul_le_mul
              (ih (h-j) (by omega) z.1) (ih (h-j) (by omega) z.2)).trans
              (children_cap a c e (by omega)))
          · exact (Nat.le_add_right _ 2).trans (fork_count l (by simp [l])).le
        rw [shapes]
        refine (batch _ _ (2^d*b) step).trans ?_
        rw [List.length_range]
        exact level_cap (by simp [d, l])

/-- The list is uniform in the polynomial and all the coordinates. The
cost counts shared addresses only inside each group. -/
theorem bounded_expansion {σ K : Type} [Field K] {t : ℕ} (l : List I) (pos : 0 < l.length) :
    ∃ groups : List (Profile I),
      groups.length ≤ 2^(l.length*l.length) * (4*t+2)^(l.length-1) ∧
      (∀ a ∈ groups, a.leaves = l.length ∧ a.longest ≤ 4*t+1 ∧
        a.total ≤ (4*t+1)*l.length) ∧
      ∀ p : MvPolynomial σ K, Formula p (2^t) → ∀ x : I → σ, (l.map x).Nodup →
        p.coeff (powers (l.map x)) =
          (groups.map fun a => packet x a (4*t+1) p).sum := by
  refine ⟨shapes (4*t+1) l, shape_count _ _, shape_budget _ _, ?_⟩
  exact fun _ small => (formula_table small le_rfl l pos).1

end DeltaCircuit.AlgebraicComplexity.Valiant.Mixed
