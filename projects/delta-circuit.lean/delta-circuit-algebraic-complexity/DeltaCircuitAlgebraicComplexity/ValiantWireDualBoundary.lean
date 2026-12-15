import DeltaCircuitAlgebraicComplexity.ValiantWireDualIdentity

/-! Choose a boundary direction before probing the interior. The scale
loss is now indexed by the original groups only, not by the addresses. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset Matrix
open scoped Classical

variable {K E I X T J D : Type} [Field K] [Fintype I] [Fintype X] [Fintype T]
  [Fintype J] [Fintype D] {v w L : ℕ}

def contract (F : I → X → X → Ends E (Fin w) → K) (C : Matrix X X K) (i : I) :=
  ∑ x, ∑ y, C x y • F i x y

theorem contract_sum (F : I → X → X → Ends E (Fin w) → K)
    (eq : ∀ x y, ∑ i, F i x y = if x = y then agree K else 0)
    (C : Matrix X X K) (norm : C.trace = 1) :
    ∀ z, agree K z = ∑ i, contract F C i z := by
  have h : ∑ i, contract F C i = agree K := by
    unfold contract
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset X))]
    simp only [← smul_sum,eq,smul_ite,smul_zero,sum_ite_eq,mem_univ,↓reduceIte]
    rw [← sum_smul]
    change C.trace • _ = _
    rw [norm,one_smul]
  intro z
  simpa only [Finset.sum_apply] using congrFun h.symm z

/-- A fixed dictionary of fewer than |X| boundary features misses one
normalized direction. The surviving coordinate can be chosen afterwards. -/
theorem missed (A : Matrix T X K) (small : Fintype.card T < Fintype.card X) :
    ∃ u : X → K, A *ᵥ u = 0 ∧ ∃ y, u y = 1 := by
  have noninj : ¬ Function.Injective A.toLin' := by
    intro inj
    have h := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_pi,Module.finrank_pi] at h
    exact (not_le_of_gt small) h
  rw [injective_iff_map_eq_zero] at noninj
  push Not at noninj
  obtain ⟨x,hx,nz⟩ := noninj
  obtain ⟨y,hy⟩ : ∃ y, x y ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  refine ⟨(x y)⁻¹ • x,?_,y,inv_mul_cancel₀ hy⟩
  change A.toLin' _ = 0
  rw [map_smul,hx,smul_zero]

def column (u : X → K) (y : X) : Matrix X X K :=
  Matrix.of fun x z => if z = y then u x else 0

theorem column_trace (u : X → K) (y : X) : (column u y).trace = u y := by
  simp [Matrix.trace,column]

theorem contract_column (F : I → X → X → Ends E (Fin w) → K) (u : X → K) (y : X) (i : I) :
    contract F (column u y) i = ∑ x, u x • F i x y := by
  simp [contract,column,ite_smul]

/-- The features can depend on every original table, but cannot depend
on the direction they are supposed to detect. -/
theorem escaping (time : J → ℕ) (b : ℕ)
    (F : I → X → X → Ends (J × D) (Fin w) → K)
    (eq : ∀ x y, ∑ i, F i x y = if x = y then agree K else 0)
    (pos : 0 < v) (grow : 0 < L) (small : Fintype.card I * b < v ^ Fintype.card D)
    (room : v * L ^ Fintype.card I ≤ w)
    (A : Matrix T X K) (few : Fintype.card T < Fintype.card X) :
    ∃ u : X → K, A *ᵥ u = 0 ∧ ∃ y, u y = 1 ∧
      ∃ k < Fintype.card I, ∃ e : Probe (J × D) K (v * L ^ (k+1)) w,
      ∃ φ : (I → K) →ₗ[K] K, Detects time (v * L ^ k) b
        (fun i => e.run (∑ x, u x • F i x y)) φ := by
  obtain ⟨u,h,y,hy⟩ := missed A few
  have total := contract_sum F eq (column u y) ((column_trace u y).trans hy)
  simp_rw [contract_column] at total
  exact ⟨u,h,y,hy,functional time b (fun i => ∑ x, u x • F i x y) total pos grow small room⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
