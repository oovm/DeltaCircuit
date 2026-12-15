import DeltaCircuitAlgebraicComplexity.ValiantCrossKernelCube

/-! An entire cover can replace one invertible intertwiner when decoding ordered products. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q : Type} [Field K] [Fintype Q] [DecidableEq Q]
namespace Tests

/-- Once the remaining intertwiners cover the entire space, they
identify coefficients of all products formed outside the cover. -/
theorem products (T : Tests K I Q) [Nonempty Q] (s c : Finset I)
    (dis : Disjoint s c) (large : Fintype.card Q < 2 ^ c.card) :
    ∃ (J : Type) (_ : Fintype J) (u v : J → EndMat Q K),
      Fintype.card J = 2 ^ s.card ∧ LinearIndependent K u ∧
      ∀ j, j ∉ s → ∀ t, u t * T.Y j = T.Y j * v t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,fun _ => 1,fun _ => 1,by simp,?_,fun j _ t => by simp⟩
    rw [Fintype.linearIndependent_iff]
    intro f h t
    simpa using h
  | @insert i s hi ih =>
    obtain ⟨J,ft,u,v,count,free,pass⟩ := ih (Finset.disjoint_of_subset_left
      (Finset.subset_insert _ _) dis)
    let U (b : Bool × J) := if b.1 then T.L i * u b.2 else u b.2
    let V (b : Bool × J) := if b.1 then T.R i * v b.2 else v b.2
    have intertwine (j : I) (hj : j ∉ insert i s) (b : Bool × J) :
        U b * T.Y j = T.Y j * V b := by
      simp only [Finset.mem_insert,not_or] at hj
      obtain ⟨b,t⟩ := b
      cases b
      · exact pass j hj.2 t
      · change T.L i * u t * T.Y j = T.Y j * (T.R i * v t)
        rw [Matrix.mul_assoc,pass j hj.2,← Matrix.mul_assoc,T.off i j (Ne.symm hj.1),
          Matrix.mul_assoc]
    refine ⟨Bool × J,inferInstance,U,V,?_,?_,intertwine⟩
    · rw [Fintype.card_prod,Fintype.card_bool,count,Finset.card_insert_of_notMem hi,
        pow_succ,mul_comm]
    rw [Fintype.linearIndependent_iff] at free ⊢
    intro f h
    have hv : ∑ b, f b • V b = 0 := by
      suffices z : (∑ b, f b • V b)ᵀ = 0 by simpa using congrArg Matrix.transpose z
      apply T.dual.cover c large
      intro j hj
      change (∑ b, f b • V b)ᵀ * (T.Y j)ᵀ = 0
      rw [← transpose_mul]
      have qj : j ∉ insert i s := fun e => Finset.disjoint_left.mp dis e hj
      have q := congrArg (fun W => W * T.Y j) h
      simp only [Matrix.sum_mul,Matrix.smul_mul,intertwine j qj,Matrix.zero_mul] at q
      rw [Matrix.mul_sum]
      simp only [Matrix.mul_smul,q,transpose_zero]
    let a (b : Bool) := ∑ j, f (b,j) • u j
    let d (b : Bool) := ∑ j, f (b,j) • v j
    have link (b : Bool) : a b * T.Y i = T.Y i * d b := by
      simp only [a,d,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,pass i hi]
    have A : T.L i * a true + a false = 0 := by
      rw [Fintype.sum_prod_type,Fintype.sum_bool] at h
      simpa only [U,ite_true,Bool.false_eq_true,ite_false,a,Matrix.mul_sum,Matrix.mul_smul] using h
    have D : T.R i * d true + d false = 0 := by
      rw [Fintype.sum_prod_type,Fintype.sum_bool] at hv
      simpa only [V,ite_true,Bool.false_eq_true,ite_false,d,Matrix.mul_sum,Matrix.mul_smul] using hv
    have e : d true = 0 := by
      calc
        d true = (T.L i * T.Y i - T.Y i * T.R i) * d true := by
          rw [T.diag,Matrix.one_mul]
        _ = (T.L i * a true + a false) * T.Y i - T.Y i * (T.R i * d true + d false) := by
          rw [Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc (T.L i) (a true),
            link,link,Matrix.mul_assoc,Matrix.mul_assoc]
          abel
        _ = 0 := by rw [A,D,Matrix.zero_mul,Matrix.mul_zero,sub_zero]
    have a1 : a true = 0 := by
      apply T.cover c large
      intro j hj
      have out : j ∉ s := fun f => Finset.disjoint_left.mp dis (Finset.mem_insert_of_mem f) hj
      have fwd : a true * T.Y j = T.Y j * d true := by
        simp only [a,d,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,pass j out]
      rw [fwd,e,Matrix.mul_zero]
    have a0 : a false = 0 := by simpa [a1] using A
    rintro ⟨b,t⟩
    cases b
    · exact free (fun x => f (false,x)) a0 t
    · exact free (fun x => f (true,x)) a1 t

theorem count_outside (T : Tests K I Q) [Nonempty Q] (s c : Finset I)
    (dis : Disjoint s c) (large : Fintype.card Q < 2 ^ c.card) :
    2 ^ s.card ≤ Fintype.card Q ^ 2 := by
  obtain ⟨J,ft,u,v,count,free,_⟩ := T.products s c dis large
  have b := free.fintype_card_le_finrank
  rw [count] at b
  simpa only [EndMat,Module.finrank_matrix,Module.finrank_self,mul_one,sq] using b

end Tests

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
