import DeltaCircuitAlgebraicComplexity.ValiantSweepTriangleFormula

/-! Recover a separated table from actual rows and columns. Neither
index set needs to be nonempty, including for the zero table. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Submodule Module
open scoped Classical

variable {X I J K : Type} [Field K] [Fintype X] [Fintype I] [Fintype J]

omit [Fintype X] [Fintype I] in
theorem coordinate_reader (B : X → I → K) (q : J → X)
    (spanEq : span K (Set.range (B ∘ q)) = span K (Set.range B))
    (ind : LinearIndependent K (B ∘ q)) :
    ∃ L : (I → K) →ₗ[K] J → K, ∀ y, ∑ j, L (B y) j • B (q j) = B y := by
  let T : (J → K) →ₗ[K] I → K := ∑ j, (LinearMap.proj j : (J → K) →ₗ[K] K).smulRight (B (q j))
  have val (a : J → K) : T a = ∑ j, a j • B (q j) := by simp [T,LinearMap.sum_apply]
  have inj : T.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a zero
    rw [val] at zero
    exact funext (Fintype.linearIndependent_iff.mp ind a zero)
  obtain ⟨L,inv⟩ := LinearMap.exists_leftInverse_of_injective T inj
  refine ⟨L,fun y => ?_⟩
  have mem : B y ∈ span K (Set.range (B ∘ q)) := by
    rw [spanEq]
    exact subset_span (Set.mem_range_self y)
  obtain ⟨a,repr⟩ := (mem_span_range_iff_exists_fun K).mp mem
  have image : T a = B y := (val a).trans repr
  have left : L (T a) = a := DFunLike.congr_fun inv a
  rw [← image,left,← val]

omit [Fintype X] [Fintype J] in
theorem reader_coeff (L : (I → K) →ₗ[K] J → K) :
    ∃ w : J → I → K, ∀ z : I → K, ∀ j, L z j = ∑ i, z i * w j i := by
  refine ⟨fun j i => L (Pi.single i 1) j,fun z j => ?_⟩
  have eq : ∑ i : I, z i • (Pi.single i 1 : I → K) = z := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  have h := DFunLike.congr_arg L eq
  rw [map_sum] at h
  rw [← h]
  simp [Finset.sum_apply]

theorem skeleton {F : X → X → K} {r : ℕ} (low : Separated F r) :
    ∃ (A D : Type) (_ : Fintype A) (_ : Fintype D) (p : A → X) (q : D → X) (w : D → A → K),
      Fintype.card A ≤ r ∧ Fintype.card D ≤ r ∧
      ∀ x y, F x y = ∑ j, (∑ i, F (p i) y * w j i) * F x (q j) := by
  obtain ⟨A,p,inj,rows,ind⟩ := exists_linearIndependent' K F
  let _ := Fintype.ofInjective p inj
  have bound : Fintype.card A ≤ r := by
    have rank := low.rank_le
    rw [Matrix.rank_eq_finrank_span_row] at rank
    rw [← finrank_span_eq_card ind,rows]
    exact rank
  let B := fun y i => F (p i) y
  obtain ⟨D,q,inj',cols,ind'⟩ := exists_linearIndependent' K B
  let _ := Fintype.ofInjective q inj'
  have count : Fintype.card D ≤ r := by
    have le := ind'.fintype_card_le_finrank
    rw [Module.finrank_pi] at le
    exact le.trans bound
  obtain ⟨L,decode⟩ := coordinate_reader B q cols ind'
  obtain ⟨w,coef⟩ := reader_coeff L
  refine ⟨A,D,inferInstance,inferInstance,p,q,w,bound,count,?_⟩
  intro x y
  have mem : F x ∈ span K (Set.range (F ∘ p)) := by
    rw [rows]
    exact subset_span (Set.mem_range_self x)
  obtain ⟨a,repr⟩ := (mem_span_range_iff_exists_fun K).mp mem
  let read : (A → K) →ₗ[K] K := ∑ i, a i • (LinearMap.proj i : (A → K) →ₗ[K] K)
  have value (z) : read (B z) = F x z := by
    have atz := congrFun repr z
    simpa [read,B,LinearMap.sum_apply,Finset.sum_apply] using atz
  have recov := DFunLike.congr_arg read (decode y)
  rw [map_sum,value] at recov
  symm
  simpa only [map_smul,smul_eq_mul,value,coef,B] using recov

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
