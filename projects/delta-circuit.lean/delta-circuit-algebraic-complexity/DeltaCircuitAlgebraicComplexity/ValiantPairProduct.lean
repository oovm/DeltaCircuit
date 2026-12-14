import DeltaCircuitAlgebraicComplexity.ValiantLayerFormula

/-!
An inexpensive formula checks only the joins within consecutive pairs.
It keeps every connected path, independently of the matrix width.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Paired
open Finset MvPolynomial

variable {I Q : Type} [Fintype Q] [DecidableEq Q]

def block (K : Type) [Field K] (Q : Type) [Fintype Q] (i j : I) :
    MvPolynomial (Var I Q) K :=
  ∑ z : Q × Q × Q, X (i,z.1,z.2.1) * X (j,z.2.2,z.1)

def poly (K : Type) [Field K] (Q : Type) [Fintype Q] :
    List I → MvPolynomial (Var I Q) K
  | [] => 1
  | [i] => ∑ z : Q × Q, X (i,z)
  | i::j::l => block K Q i j * poly K Q l

theorem cost (K : Type) [Field K] (Q : Type) [Fintype Q] (l : List I) :
    Formula (poly K Q l) (l.length * (2*Fintype.card Q^3 + Fintype.card Q^2 + 1)) := by
  match l with
  | [] => exact ⟨_, .leaf (.inl ⟨1, by simp [poly]⟩), Nat.zero_le _⟩
  | [i] =>
    obtain ⟨_,t,c⟩ := Formula.sum (s := 0) univ
      (fun z : Q × Q => (X (i,z) : MvPolynomial (Var I Q) K))
      (fun _ _ => ⟨_,.leaf (.inr ⟨_,rfl⟩),le_rfl⟩)
    rw [poly]
    refine ⟨_,t,c.trans ?_⟩
    simp only [card_univ,Fintype.card_prod,List.length_cons,List.length_nil,
      zero_add,mul_one,one_mul,pow_two]
    omega
  | i::j::l =>
    obtain ⟨_,t,c⟩ := Formula.sum (s := 1) univ
      (fun z : Q × Q × Q => (X (i,z.1,z.2.1) * X (j,z.2.2,z.1) : MvPolynomial (Var I Q) K))
      (fun _ _ => ⟨_,Tree.mul (.leaf (.inr ⟨_,rfl⟩)) (.leaf (.inr ⟨_,rfl⟩)),le_rfl⟩)
    obtain ⟨_,u,d⟩ := cost K Q l
    rw [poly,block]
    refine ⟨_,t.mul u,?_⟩
    rw [card_univ,Fintype.card_prod,Fintype.card_prod,← pow_two,← pow_succ',mul_comm] at c
    rw [show 2 + 1 = (3 : ℕ) by rfl] at c
    rw [List.length_cons,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    omega

omit [DecidableEq Q] in
private theorem absent (K : Type) [Field K] (i : I) (z : Q × Q) (l : List I)
    (fresh : i ∉ l) : pderiv (i,z) (poly K Q l) = 0 := by
  match l with
  | [] => simp [poly]
  | [j] =>
    rw [poly,map_sum]
    simp only [List.mem_singleton] at fresh
    exact sum_eq_zero fun _ _ => pderiv_X_of_ne fun eq => fresh (congrArg Prod.fst eq.symm)
  | j::k::l =>
    simp only [List.mem_cons,not_or] at fresh
    rw [poly,pderiv_mul,absent K i z l fresh.2.2,mul_zero,add_zero,block,map_sum]
    apply mul_eq_zero_of_left
    apply sum_eq_zero
    intro t _
    rw [pderiv_mul,
      pderiv_X_of_ne (fun eq => fresh.1 (congrArg (fun z : Var I Q => z.1) eq.symm)),
      pderiv_X_of_ne (fun eq => fresh.2.1 (congrArg (fun z : Var I Q => z.1) eq.symm)),
      zero_mul,mul_zero,add_zero]

private theorem block_read (K : Type) [Field K] (i j : I) (ne : i ≠ j) (x y : Q × Q) :
    pderiv (j,y) (pderiv (i,x) (block K Q i j)) =
      if x.1 = y.2 then 1 else 0 := by
  classical
  rw [block,map_sum,map_sum]
  have term (t : Q × Q × Q) :
      pderiv (j,y) (pderiv (i,x)
        (X (i,t.1,t.2.1) * X (j,t.2.2,t.1) : MvPolynomial (Var I Q) K)) =
      if (t.1,t.2.1) = x ∧ (t.2.2,t.1) = y then 1 else 0 := by
    have other : (j,t.2.2,t.1) ≠ (i,x) := fun e => ne (congrArg Prod.fst e.symm)
    rw [pderiv_mul,pderiv_X_of_ne other,mul_zero,add_zero]
    by_cases h : (t.1,t.2.1) = x
    · rw [h,pderiv_X_self,one_mul]
      by_cases h' : (t.2.2,t.1) = y
      · rw [h',pderiv_X_self]; simp
      · rw [pderiv_X_of_ne (fun e => h' (congrArg Prod.snd e))]; simp [h']
    · rw [pderiv_X_of_ne (fun e => h (congrArg Prod.snd e)),zero_mul,map_zero]
      simp [h]
  simp_rw [term]
  rw [sum_eq_single (x.1,x.2,y.1)]
  · rcases x with ⟨u,v⟩
    rcases y with ⟨a,b⟩
    simp
  · rintro ⟨a,b,c⟩ _ ne'
    exact ite_eq_right fun ⟨h,g⟩ => ne' (by
      rw [← h,← g])
  · simp

theorem step (K : Type) [Field K] (i j : I) (l : List I)
    (nd : (i::j::l).Nodup) (e : I → Q × Q) :
    Mixed.read (pick e) (i::j::l) (poly K Q (i::j::l)) =
      if (e i).1 = (e j).2 then Mixed.read (pick e) l (poly K Q l) else 0 := by
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  rw [Mixed.read,Mixed.read,pick,pick,poly,pderiv_mul,absent K i _ l nd.1.2,mul_zero,
    add_zero,pderiv_mul,absent K j _ l nd.2.1,mul_zero,add_zero,block_read K i j nd.1.1]
  split <;> simp

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Paired
