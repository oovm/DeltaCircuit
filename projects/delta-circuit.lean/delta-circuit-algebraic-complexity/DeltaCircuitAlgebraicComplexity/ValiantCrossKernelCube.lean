import DeltaCircuitAlgebraicComplexity.ValiantCrossExponential

/-! Several singular mismatches can replace an invertible block by covering the target together. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q : Type} [Field K] [Fintype Q] [DecidableEq Q]

/-- Intertwining is tested by two actions, one on each side of a
possibly singular mismatch. The two actions need not agree. -/
structure Tests (K I Q : Type) [Field K] [Fintype Q] [DecidableEq Q] where
  L : I → EndMat Q K
  R : I → EndMat Q K
  Y : I → EndMat Q K
  diag : ∀ i, L i * Y i - Y i * R i = 1
  off : ∀ i j, i ≠ j → L i * Y j = Y j * R i

namespace Tests

def dual (T : Tests K I Q) : Tests K I Q where
  L i := -(T.R i)ᵀ
  R i := -(T.L i)ᵀ
  Y i := (T.Y i)ᵀ
  diag i := by
    rw [Matrix.neg_mul,Matrix.mul_neg,← transpose_mul,← transpose_mul,
      neg_sub_neg,← transpose_sub,T.diag,transpose_one]
  off i j ne := by
    rw [Matrix.neg_mul,Matrix.mul_neg,← transpose_mul,← transpose_mul,T.off i j ne]

/-- A common kernel vector supplies an independent binary choice for
every annihilating test. Multiplication by R i preserves every other
kernel and its own test recovers the original vector. -/
theorem kernel_cube (T : Tests K I Q) (s : Finset I) (x : Q → K) (nz : x ≠ 0)
    (kill : ∀ i ∈ s, (T.Y i).mulVec x = 0) :
    ∃ (J : Type) (_ : Fintype J) (w : J → Q → K),
      Fintype.card J = 2 ^ s.card ∧ LinearIndependent K w ∧
      ∀ i, i ∉ s → (T.Y i).mulVec x = 0 → ∀ t, (T.Y i).mulVec (w t) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,fun _ => x,by simp,?_,fun _ _ h _ => h⟩
    rw [Fintype.linearIndependent_iff]
    intro c h t
    simpa [nz] using h
  | @insert i s hi ih =>
    obtain ⟨J,ft,w,count,free,pass⟩ := ih (fun j hj => kill j (Finset.mem_insert_of_mem hj))
    let g (b : Bool × J) := if b.1 then (T.R i).mulVec (w b.2) else w b.2
    refine ⟨Bool × J,inferInstance,g,?_,?_,?_⟩
    · rw [Fintype.card_prod,Fintype.card_bool,count,Finset.card_insert_of_notMem hi,
        pow_succ,mul_comm]
    · rw [Fintype.linearIndependent_iff] at free ⊢
      intro c h
      let u (b : Bool) := ∑ t, c (b,t) • w t
      have cu (b : Bool) : (T.Y i).mulVec (u b) = 0 := by
        change (T.Y i).mulVecLin (u b) = 0
        simp only [u,map_sum,map_smul,mulVecLin_apply,pass i hi (kill i (Finset.mem_insert_self _ _)),
          smul_zero,Finset.sum_const_zero]
      have z : u false + (T.R i).mulVec (u true) = 0 := by
        change u false + (T.R i).mulVecLin (u true) = 0
        rw [Fintype.sum_prod_type,Fintype.sum_bool] at h
        simpa only [g,ite_true,Bool.false_eq_true,ite_false,u,map_sum,map_smul,
          mulVecLin_apply,add_comm] using h
      have yz := congrArg (fun p => (T.Y i).mulVec p) z
      simp only [mulVec_add,cu,zero_add,mulVec_zero] at yz
      have b := congrArg (fun M => Matrix.mulVec M (u true)) (T.diag i)
      simp only [sub_mulVec,← mulVec_mulVec,cu,mulVec_zero,yz,sub_zero,one_mulVec] at b
      have a : u false = 0 := by simpa [← b] using z
      rintro ⟨b',t⟩
      cases b'
      · exact free (fun x => c (false,x)) a t
      · exact free (fun x => c (true,x)) b.symm t
    · rintro j hj y ⟨b,t⟩
      simp only [Finset.mem_insert,not_or] at hj
      cases b
      · exact pass j hj.2 y t
      · change (T.Y j).mulVec ((T.R i).mulVec (w t)) = 0
        rw [mulVec_mulVec,← T.off i j (Ne.symm hj.1),← mulVec_mulVec,pass j hj.2 y,mulVec_zero]

theorem kernel_limit (T : Tests K I Q) (s : Finset I)
    (large : Fintype.card Q < 2 ^ s.card) (x : Q → K)
    (kill : ∀ i ∈ s, (T.Y i).mulVec x = 0) : x = 0 := by
  by_contra nz
  obtain ⟨J,ft,w,count,free,_⟩ := T.kernel_cube s x nz kill
  have b := free.fintype_card_le_finrank
  rw [count,Module.finrank_pi] at b
  exact (not_le_of_gt large) b

theorem cover (T : Tests K I Q) (s : Finset I)
    (large : Fintype.card Q < 2 ^ s.card) (M : EndMat Q K)
    (kill : ∀ i ∈ s, M * T.Y i = 0) : M = 0 := by
  suffices h : Mᵀ = 0 by simpa using congrArg Matrix.transpose h
  apply Matrix.ext_of_mulVec_single
  intro t
  rw [zero_mulVec]
  apply T.dual.kernel_limit s large
  intro i hi
  change (T.Y i)ᵀ *ᵥ Mᵀ *ᵥ Pi.single t 1 = 0
  rw [mulVec_mulVec,← transpose_mul,kill i hi,transpose_zero,zero_mulVec]

end Tests

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
