import DeltaCircuitAlgebraicComplexity.ValiantCrossPartner

/-! Decode every ordered subset product by peeling one commutator at a time. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q : Type} [Field K] [Fintype Q] [DecidableEq Q]

/-- Left multiplication by the pivot tests the new leading letter.
There is no commutativity hypothesis among the letters themselves. -/
theorem separate_head (L X Y D U V : EndMat Q K)
    (dy : L*X - X*L = Y) (inv : D*Y = 1)
    (cu : L*U = U*L) (cv : L*V = V*L) (zero : U + X*V = 0) :
    U = 0 ∧ V = 0 := by
  have h : Y*V = 0 := by
    calc
      Y*V = L*(U + X*V) - (U + X*V)*L := by
        rw [← dy,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,cu,
          Matrix.mul_assoc X L V,cv,Matrix.mul_assoc L,Matrix.mul_assoc X V L]
        abel
      _ = 0 := by rw [zero,Matrix.mul_zero,Matrix.zero_mul,sub_self]
  have v : V = 0 := by
    have e := congrArg (fun W => D * W) h
    simpa only [← Matrix.mul_assoc,inv,Matrix.one_mul,Matrix.mul_zero] using e
  exact ⟨by simpa [v] using zero,v⟩

/-- Each subset is encoded by its ordered product. Decode the first
letter before processing the tail, so the invertible output need not
commute with any letter, even in positive characteristic. -/
theorem independent_words (L X : I → EndMat Q K) (Y D : EndMat Q K)
    (inv : D*Y = 1) (diag : ∀ i, L i * X i - X i * L i = Y)
    (other : ∀ i j, i ≠ j → L i * X j = X j * L i)
    [Nonempty Q] (s : Finset I) :
    ∃ (T : Type) (_ : Fintype T) (w : T → EndMat Q K),
      Fintype.card T = 2 ^ s.card ∧ LinearIndependent K w ∧
      ∀ i, i ∉ s → ∀ t, L i * w t = w t * L i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,fun _ => 1,by simp,?_,fun i _ _ => by simp⟩
    rw [Fintype.linearIndependent_iff]
    intro c h t
    simpa using h
  | @insert i s hi ih =>
    obtain ⟨T,ft,w,count,free,pass⟩ := ih
    let g (b : Bool × T) := if b.1 then X i * w b.2 else w b.2
    refine ⟨Bool × T,inferInstance,g,?_,?_,?_⟩
    · rw [Fintype.card_prod,Fintype.card_bool,count,Finset.card_insert_of_notMem hi,
        pow_succ,mul_comm]
    · rw [Fintype.linearIndependent_iff] at free ⊢
      intro c h
      let u (b : Bool) := ∑ t, c (b,t) • w t
      have cu (b : Bool) : L i * u b = u b * L i := by
        simp only [u,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,pass i hi]
      have z : u false + X i * u true = 0 := by
        rw [Fintype.sum_prod_type,Fintype.sum_bool] at h
        simpa only [g,if_true,Bool.false_eq_true,if_false,u,Matrix.mul_sum,Matrix.mul_smul,
          add_comm] using h
      obtain ⟨a,b⟩ := separate_head _ _ _ _ _ _ (diag i) inv (cu false) (cu true) z
      rintro ⟨b',t⟩
      cases b'
      · exact free (fun x => c (false,x)) a t
      · exact free (fun x => c (true,x)) b t
    · rintro j hj ⟨b,t⟩
      simp only [Finset.mem_insert,not_or] at hj
      cases b
      · exact pass j hj.2 t
      · change L j * (X i * w t) = X i * w t * L j
        rw [← Matrix.mul_assoc,other j i hj.1,Matrix.mul_assoc,pass j hj.2,Matrix.mul_assoc]

theorem word_count [Fintype I] [Nonempty Q] (L X : I → EndMat Q K) (Y D : EndMat Q K)
    (inv : D*Y = 1) (diag : ∀ i, L i * X i - X i * L i = Y)
    (other : ∀ i j, i ≠ j → L i * X j = X j * L i) :
    2 ^ Fintype.card I ≤ Fintype.card Q ^ 2 := by
  obtain ⟨T,ft,w,size,free,_⟩ := independent_words L X Y D inv diag other Finset.univ
  have b := free.fintype_card_le_finrank
  rw [size,Finset.card_univ] at b
  simpa only [EndMat,Module.finrank_matrix,Module.finrank_self,mul_one,sq] using b

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
