import DeltaCircuitAlgebraicComplexity.ValiantReadTruncationSize

/-! A product of shifted layer sums vanishes when any layer is the
identity. The top coefficient of every choice of one edge per layer
is still one, including incompatible choices. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

variable {K I Q : Type} [Field K] [DecidableEq Q] [Fintype Q]

def deltaSum (K : Type) [Field K] (i : I) : MvPolynomial (Var I Q) K :=
  ∑ z : Q × Q, (X (i,z) - if z.1 = z.2 then 1 else 0)

def shifted (K : Type) [Field K] : List I → MvPolynomial (Var I Q) K
  | [] => 1
  | i::l => deltaSum K i * shifted K l

theorem shift_vanish {D : Type} [CommRing D] [Algebra K D] (u : Var I Q → D)
    (l : List I) (i : I) (mem : i ∈ l) (id : unitLayer u i) :
    aeval u (shifted K l) = 0 := by
  have kill : aeval u (deltaSum K i) = 0 := by
    rw [deltaSum,map_sum]
    apply sum_eq_zero
    rintro ⟨j,b⟩ _
    by_cases eq : j = b <;> simp [id _ _,eq]
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [shifted,map_mul]
    rcases List.mem_cons.mp mem with rfl | rest
    · rw [kill,zero_mul]
    · rw [ih rest,mul_zero]

theorem shift_deriv (K : Type) [Field K] (i j : I) (z : Q × Q) :
    pderiv (i,z) (deltaSum K j) = if i = j then 1 else 0 := by
  rw [deltaSum,map_sum]
  have one (u : Q × Q) : pderiv (i,z) (X (j,u) - if u.1 = u.2 then 1 else 0 :
      MvPolynomial (Var I Q) K) = if i = j ∧ z = u then 1 else 0 := by
    split <;> simp [pderiv_X, Pi.single_apply,eq_comm]
  simp only [one]
  by_cases e : i = j <;> simp [e]

theorem shift_absent (K : Type) [Field K] (i : I) (z : Q × Q) (l : List I) (out : i ∉ l) :
    pderiv (i,z) (shifted K l) = 0 := by
  induction l with
  | nil => simp [shifted]
  | cons j l ih =>
    rw [List.mem_cons,not_or] at out
    rw [shifted,pderiv_mul,shift_deriv,ite_eq_right out.1,ih out.2,zero_mul,mul_zero,add_zero]

theorem shift_coeff (K : Type) [Field K] (l : List I) (nd : l.Nodup) (e : I → Q × Q) :
    (shifted K l).coeff (Mixed.powers (l.map (pick e))) = 1 := by
  rw [← Mixed.read_coeff (pick e) l (pick_nodup l nd e)]
  induction l with
  | nil => simp [Mixed.read,shifted]
  | cons i l ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [Mixed.read,shifted,pick,pderiv_mul,shift_deriv,ite_eq_left rfl,
      shift_absent K _ _ _ fresh,one_mul,mul_zero,add_zero]
    exact ih rest

theorem shift_size (K : Type) [Field K] [Nonempty Q] (l : List I) :
    Leaves (shifted K l : MvPolynomial (Var I Q) K) (1+l.length*(Fintype.card Q^2*2)) := by
  induction l with
  | nil => exact ⟨0,.leaf (.inl ⟨1,by simp [shifted]⟩),by simp⟩
  | cons i l ih =>
    have size : Leaves (deltaSum K i : MvPolynomial (Var I Q) K) (Fintype.card Q^2*2) := by
      rw [pow_two,← Fintype.card_prod,← card_univ,deltaSum]
      apply Leaves.sum _ univ_nonempty
      intro z _
      refine ⟨_,Tree.sub (.leaf (.inr ⟨_,rfl⟩)) (Tree.leaf ?_),?_⟩
      · split
        · exact .inl ⟨1,by simp⟩
        · exact .inl ⟨0,by simp⟩
      · exact le_rfl
    obtain ⟨a,x,ha⟩ := size
    obtain ⟨b,y,hb⟩ := ih
    rw [shifted,List.length_cons,Nat.succ_mul]
    exact ⟨_,x.mul y,by omega⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
