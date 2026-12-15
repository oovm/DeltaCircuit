import DeltaCircuitAlgebraicComplexity.ValiantCrossEveryAddress

/-! Move arbitrary nonzero directions to the pivot and prohibit a common zero in either factor. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I] {e : ℕ}

namespace Scheme

/-- Place the prescribed direction at one chosen index. The remaining
columns pay for that same choice, preserving every crossover identity. -/
theorem place_pair (X : Scheme K I Q R S) (w : I → K) (a : I) (ha : w a ≠ 0) :
    ∃ Y : Scheme K I Q R S, Y.A a = ∑ i, w i • X.A i ∧ Y.D a = ∑ i, w i • X.D i := by
  let A := ∑ i, w i • X.A i
  let D := ∑ i, w i • X.D i
  let B := (w a)⁻¹ • X.B a
  let C := (w a)⁻¹ • X.C a
  have row (j : I) : A * X.B j + X.C j * D = w j • (1 : EndMat Q K) := by
    rw [add_comm]
    exact X.swap.mix_column w j
  have diag : A * B + C * D = 1 := by
    simp only [B,C,Matrix.mul_smul,Matrix.smul_mul,← smul_add,row,smul_smul,inv_mul_cancel₀ ha,one_smul]
  have col (i : I) (ne : i ≠ a) : X.A i * B + C * X.D i = 0 := by
    simp only [B,C,Matrix.mul_smul,Matrix.smul_mul,← smul_add,X.off i a ne,smul_zero]
  let P (i : I) := if i = a then A else X.A i
  let T (i : I) := if i = a then D else X.D i
  let U (j : I) := if j = a then B else X.B j - w j • B
  let V (j : I) := if j = a then C else X.C j - w j • C
  have eq (i j : I) : P i * U j + V j * T i = X.A i * X.B j + X.C j * X.D i := by
    by_cases hi : i = a
    · subst i
      by_cases hj : j = a
      · subst j
        simpa [P,T,U,V,X.diag] using diag
      · simp only [P,T,U,V,ite_true,ite_eq_right_of_eq_false _ _ (eq_false hj),Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
          Matrix.smul_mul,sub_add_sub_comm,← smul_add,diag,row,X.off a j (Ne.symm hj),sub_self]
    · by_cases hj : j = a
      · subst j
        simpa [P,T,U,V,hi,X.off i a hi] using col i hi
      · simp only [P,T,U,V,ite_eq_right_of_eq_false _ _ (eq_false hi),ite_eq_right_of_eq_false _ _ (eq_false hj),Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
          Matrix.smul_mul,sub_add_sub_comm,← smul_add,col i hi,smul_zero,sub_zero]
  exact ⟨⟨P,U,V,T,fun i => (eq i i).trans (X.diag i),
    fun i j ne => (eq i j).trans (X.off i j ne)⟩,by simp [P,A,T,D]⟩

theorem place_direction (X : Scheme K I Q R S) (w : I → K) (a : I) (ha : w a ≠ 0) :
    ∃ Y : Scheme K I Q R S, Y.D a = ∑ i, w i • X.D i := by
  obtain ⟨Y,_,h⟩ := X.place_pair w a ha
  exact ⟨Y,h⟩

/-- This is a nonsingular bilinear map on the address space and
the input space. The same statement applies after scalar extension. -/
theorem no_zero_pair (X : Scheme K I Q R S)
    (size : Fintype.card Q ≤ Fintype.card I)
    (cap : Fintype.card R + Fintype.card S ≤ 2 * Fintype.card Q + e)
    (big : 75*e+106 < Fintype.card Q)
    (w : I → K) (x : Q → K) (hw : w ≠ 0) (hx : x ≠ 0) :
    (∑ i, w i • X.D i) *ᵥ x ≠ 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hw
  obtain ⟨Y,eq⟩ := X.place_direction w a ha
  rw [← eq]
  have h := Y.all_full a size cap big
  obtain ⟨n,T,L,hn,_,_,fix⟩ := kernel_split (Y.D a)
  have nz : n = 0 := by omega
  subst n
  intro kill
  apply hx
  rw [← fix x kill,← mulVec_mulVec]
  have zero : L *ᵥ x = 0 := by ext i; exact Fin.elim0 i
  rw [zero,mulVec_zero]

end Scheme

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
