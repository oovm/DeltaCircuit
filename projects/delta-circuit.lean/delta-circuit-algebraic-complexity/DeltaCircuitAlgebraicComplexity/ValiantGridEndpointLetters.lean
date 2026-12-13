import DeltaCircuitAlgebraicComplexity.ValiantGridEndpointRowBudget

/-! Count the letters actually used at a specified site. A demanded line
contributes a binary choice only at its own two endpoints. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k n : ℕ} {K A : Type} [Field K] [Fintype A] {e : Fin d}
  {z w : Format (Arena d) K} {s : Arena d}

open scoped Classical in
def letters (z : Format (Arena d) K) (s : Arena d) : Finset z.alphabet :=
  let := z.finite
  (Finset.univ.filter fun y => z.data y ≠ 0).image (fun y => y s)

theorem mem_letters {a : z.alphabet} :
    a ∈ letters z s ↔ ∃ y, z.data y ≠ 0 ∧ y s = a := by
  classical
  simp [letters]

theorem letters_pair (z w : Format (Arena d) K) (s : Arena d) :
    (letters (z.pair w) s).card ≤ (letters z s).card * (letters w s).card := by
  classical
  rw [← Finset.card_product]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨y,h,rfl⟩ := mem_letters.mp ha
  change z.data (fun i => (y i).1) * w.data (fun i => (y i).2) ≠ 0 at h
  exact Finset.mem_product.mpr ⟨mem_letters.mpr ⟨_,left_ne_zero_of_mul h,rfl⟩,
    mem_letters.mpr ⟨_,right_ne_zero_of_mul h,rfl⟩⟩

theorem line_letter (K : Type) [Field K] (a e : Fin d) (b : Bool)
    {y : Arena d → (demand K a).alphabet} (hy : (demand K a).data y ≠ 0) (h : a ≠ e) :
    y (tipAt e b) = false := by
  classical
  rw [demand_array K a true] at hy
  obtain ⟨v,_,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have eq : share false (onLine a true) v = y := by
    by_contra bad
    exact ne (ite_eq_right bad)
  rw [← eq]
  simp [share,onLine,tipAt,Ne.symm h]
  rfl

theorem block_letters (K : Type) [Field K] (l : List (Fin d)) (e : Fin d) (b : Bool) :
    (letters (block K l) (tipAt e b)).card ≤ 2 ^ l.count e := by
  classical
  induction l with
  | nil =>
    change (letters (oneBox (Arena d) K) (tipAt e b)).card ≤ 2 ^ ([] : List (Fin d)).count e
    rw [List.count_nil,pow_zero,Finset.card_le_one]
    exact fun _ _ _ _ => Subsingleton.elim (α := Unit) _ _
  | cons a l ih =>
    apply (letters_pair (demand K a) (block K l) (tipAt e b)).trans
    by_cases eq : a = e
    · subst a
      rw [List.count_cons_self,pow_succ']
      have h : (letters (demand K e) (tipAt e b)).card ≤ 2 :=
        (Finset.card_le_univ (α := Bool) _).trans (by simp)
      exact Nat.mul_le_mul h ih
    · have h : (letters (demand K a) (tipAt e b)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        obtain ⟨u,hu,rfl⟩ := mem_letters.mp hx
        obtain ⟨v,hv,rfl⟩ := mem_letters.mp hy
        exact (line_letter K a e b hu eq).trans (line_letter K a e b hv eq).symm
      simpa [List.count_cons,eq,Ne.symm eq] using Nat.mul_le_mul h ih

theorem power_letters (K : Type) [Field K] (n : ℕ) (e : Fin d) (b : Bool) :
    (letters (copies (fullBlock d K) n) (tipAt e b)).card ≤ 2^n := by
  classical
  induction n with
  | zero =>
    rw [pow_zero,Finset.card_le_one]
    exact fun _ _ _ _ => Subsingleton.elim (α := Unit) _ _
  | succ n ih =>
    have h := block_letters K (List.finRange d) e b
    rw [pow_succ']
    exact (letters_pair (fullBlock d K) (copies (fullBlock d K) n) (tipAt e b)).trans (Nat.mul_le_mul
      (h.trans (by simp)) ih)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
