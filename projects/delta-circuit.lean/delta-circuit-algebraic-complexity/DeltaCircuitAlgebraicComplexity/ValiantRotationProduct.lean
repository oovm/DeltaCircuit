import DeltaCircuitAlgebraicComplexity.ValiantPairSeparation

/-!
A formula for a cyclic permutation on the alternating coefficient table.
A summand stores the initial letter. The remaining factors compare the
two entries of each consecutive pair, with special handling at the end.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Rotation
open Finset MvPolynomial

variable {I Q : Type} [Fintype Q] [DecidableEq Q]

def domain (z : Q) (l : List I) : Finset (Q × Q) :=
  if l.isEmpty then univ.filter (fun p => p.1 = z) else univ

def partner (a : Q) (l : List I) (p : Q × Q) : Q × Q :=
  if l.isEmpty then (a,p.2) else p

def block (K : Type) [Field K] (a z : Q) (i j : I) (l : List I) :
    MvPolynomial (Var I Q) K :=
  ∑ p ∈ domain z l, X (i,p) * X (j,partner a l p)

def tail (K : Type) [Field K] (a z : Q) : List I → MvPolynomial (Var I Q) K
  | [] => 1
  | [i] => X (i,a,z)
  | i::j::l => block K a z i j l * tail K a z l

def poly (K : Type) [Field K] (a b : Q) (i : I) (l : List I) :
    MvPolynomial (Var I Q) K :=
  ∑ z : Q, X (i,z,b) * tail K a z l

theorem tail_cost (K : Type) [Field K] (a z : Q) (l : List I) :
    Formula (tail K a z l) (l.length * (Fintype.card Q^2 + 1)) := by
  match l with
  | [] => exact ⟨_,.leaf (.inl ⟨1,by simp [tail]⟩),Nat.zero_le _⟩
  | [i] => exact ⟨_,.leaf (.inr ⟨_,rfl⟩),Nat.zero_le _⟩
  | i::j::l =>
    obtain ⟨_,t,c⟩ := Formula.sum (s := 1) (domain z l)
      (fun p => (X (i,p) * X (j,partner a l p) : MvPolynomial (Var I Q) K))
      (fun _ _ => ⟨_,Tree.mul (.leaf (.inr ⟨_,rfl⟩)) (.leaf (.inr ⟨_,rfl⟩)),le_rfl⟩)
    obtain ⟨_,u,d⟩ := tail_cost K a z l
    rw [tail,block]
    refine ⟨_,t.mul u,?_⟩
    have cap := card_le_univ (domain z l)
    rw [Fintype.card_prod,← pow_two] at cap
    rw [List.length_cons,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    omega

theorem cost (K : Type) [Field K] (a b : Q) (i : I) (l : List I) :
    Formula (poly K a b i l) (Fintype.card Q * (l.length * (Fintype.card Q^2 + 1) + 2)) := by
  rw [poly]
  have h := Formula.sum (s := l.length * (Fintype.card Q^2 + 1) + 1) univ
    (fun z => X (i,z,b) * tail K a z l) (by
      intro z _
      obtain ⟨_,t,c⟩ := tail_cost K a z l
      exact ⟨_,Tree.mul (.leaf (.inr ⟨_,rfl⟩)) t,by omega⟩)
  simpa only [card_univ] using h

private theorem absent (K : Type) [Field K] (a z : Q) (i : I) (x : Q × Q) (l : List I)
    (fresh : i ∉ l) : pderiv (i,x) (tail K a z l) = 0 := by
  match l with
  | [] => simp [tail]
  | [j] =>
    rw [tail]
    exact pderiv_X_of_ne fun eq => fresh (List.mem_singleton.mpr (congrArg Prod.fst eq.symm))
  | j::k::l =>
    simp only [List.mem_cons,not_or] at fresh
    rw [tail,pderiv_mul,absent K a z i x l fresh.2.2,mul_zero,add_zero,block,map_sum]
    apply mul_eq_zero_of_left
    apply sum_eq_zero
    intro p _
    rw [pderiv_mul,
      pderiv_X_of_ne (fun eq => fresh.1 (congrArg (fun z : Var I Q => z.1) eq.symm)),
      pderiv_X_of_ne (fun eq => fresh.2.1 (congrArg (fun z : Var I Q => z.1) eq.symm)),
      zero_mul,mul_zero,add_zero]

private theorem block_read (K : Type) [Field K] (a z : Q) (i j : I) (l : List I)
    (ne : i ≠ j) (x y : Q × Q) :
    pderiv (j,y) (pderiv (i,x) (block K a z i j l)) =
      if x ∈ domain z l ∧ partner a l x = y then 1 else 0 := by
  classical
  rw [block,map_sum,map_sum]
  have term (p : Q × Q) :
      pderiv (j,y) (pderiv (i,x)
        (X (i,p) * X (j,partner a l p) : MvPolynomial (Var I Q) K)) =
      if p = x then (if partner a l x = y then 1 else 0) else 0 := by
    have other : (j,partner a l p) ≠ (i,x) := fun e => ne (congrArg Prod.fst e.symm)
    rw [pderiv_mul,pderiv_X_of_ne other,mul_zero,add_zero]
    by_cases h : p = x
    · subst p
      rw [pderiv_X_self,one_mul,ite_eq_left rfl]
      by_cases g : partner a l x = y
      · rw [g,pderiv_X_self,ite_eq_left rfl]
      · rw [pderiv_X_of_ne (fun e => g (congrArg Prod.snd e)),ite_eq_right g]
    · rw [pderiv_X_of_ne (fun e => h (congrArg Prod.snd e)),zero_mul,map_zero,ite_eq_right h]
  simp_rw [term]
  simp [ite_and]

theorem step (K : Type) [Field K] (a z : Q) (i j : I) (l : List I)
    (nd : (i::j::l).Nodup) (e : I → Q × Q) :
    Mixed.read (pick e) (i::j::l) (tail K a z (i::j::l)) =
      if e i ∈ domain z l ∧ partner a l (e i) = e j then
        Mixed.read (pick e) l (tail K a z l) else 0 := by
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  rw [Mixed.read,Mixed.read,pick,pick,tail,pderiv_mul,absent K a z i _ l nd.1.2,mul_zero,
    add_zero,pderiv_mul,absent K a z j _ l nd.2.1,mul_zero,add_zero,block_read K a z i j l nd.1.1]
  split <;> simp

theorem first (K : Type) [Field K] (a b z : Q) (i : I) (l : List I)
    (fresh : i ∉ l) : pderiv (i,z,b) (poly K a b i l) = tail K a z l := by
  rw [poly,map_sum,sum_eq_single z]
  · rw [pderiv_mul,absent K a z i _ l fresh,pderiv_X_self,one_mul,mul_zero,add_zero]
  · intro v _ ne
    rw [pderiv_mul,absent K a v i _ l fresh,
      pderiv_X_of_ne (fun eq => ne (congrArg (fun p : Var I Q => p.2.1) eq)),
      zero_mul,mul_zero,add_zero]
  · simp

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Rotation
