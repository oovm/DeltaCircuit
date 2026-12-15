import DeltaCircuitAlgebraicComplexity.ValiantForkFamily

/-! Formal coefficient tests for variables with arbitrary owners and weights. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open MvPolynomial Finset
open scoped Classical

variable {V σ K : Type} [Field K]

def mark (T : Finset V) : V →₀ ℕ := ∑ v ∈ T, Finsupp.single v 1

theorem mark_apply (T : Finset V) (v : V) : mark T v = if v ∈ T then 1 else 0 := by
  simp [mark,Finsupp.single_apply]

theorem mark_erase {T : Finset V} {v : V} (h : v ∈ T) :
    mark T = mark (T.erase v) + Finsupp.single v 1 :=
  (sum_erase_add _ _ h).symm

/-- Give each variable its own weight and one marker for its owner.
The probe reads the formal coefficient with exactly the requested markers. -/
def probe (owner : σ → V) (T : Finset V) (p : MvPolynomial σ K) (z : σ → K) : K :=
  (bind₁ (fun i => C (z i) * X (owner i)) p).coeff (mark T)

variable (a : σ → V) (T : Finset V) (p q : MvPolynomial σ K) (z : σ → K)

theorem probe_add : probe a T (p+q) z = probe a T p z + probe a T q z := by
  simp [probe]

theorem probe_sub : probe a T (p-q) z = probe a T p z - probe a T q z := by
  simp [probe]

theorem probe_scale (b : K) : probe a T (p*C b) z = probe a T p z * b := by
  rw [mul_comm,mul_comm _ b]
  simp [probe]

theorem probe_extend (i : σ) :
    probe a T (p*X i) z =
      if a i ∈ T then probe a (T.erase (a i)) p z * z i else 0 := by
  unfold probe
  rw [map_mul,bind₁_X_right,mul_left_comm,coeff_C_mul]
  by_cases h : a i ∈ T
  · rw [ite_eq_left h,mark_erase h,coeff_mul_X,mul_comm]
  · rw [ite_eq_right h,coeff_mul_X']
    simp [Finsupp.mem_support_iff,mark_apply,h]

theorem probe_const (b : K) (ne : T.Nonempty) : probe a T (C b) z = 0 := by
  obtain ⟨v,hv⟩ := ne
  have nz : mark T ≠ 0 := by
    intro h
    have e := mark_apply T v
    simp [h,hv] at e
  simp [probe,coeff_C,Ne.symm nz]

theorem probe_atom (ha : Atom p) (large : 2 ≤ T.card) : probe a T p z = 0 := by
  rcases ha with ⟨b,rfl⟩ | ⟨i,rfl⟩
  · exact probe_const a T z b (card_pos.mp (by omega))
  · rw [← one_mul (X i : MvPolynomial σ K),← map_one (C : K →+* MvPolynomial σ K),
      probe_extend]
    split
    · next h =>
      have ne : (T.erase (a i)).Nonempty := card_pos.mp (by
        rw [card_erase_of_mem h]
        omega)
      rw [probe_const a _ z 1 ne,zero_mul]
    · rfl

/-- No variable owned outside the chosen vertices affects the response. -/
theorem probe_local (y : σ → K) (same : ∀ i, a i ∈ T → z i = y i) :
    probe a T p z = probe a T p y := by
  induction p using MvPolynomial.induction_on generalizing T with
  | C b => simp [probe]
  | add p q hp hq => rw [probe_add,probe_add,hp T same,hq T same]
  | mul_X p i ih =>
    rw [probe_extend,probe_extend]
    split
    · next h =>
      rw [same i h,ih _ (fun j hj => same j (mem_of_mem_erase hj))]
    · rfl

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
