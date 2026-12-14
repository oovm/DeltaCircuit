import DeltaCircuitAlgebraicComplexity.ValiantMessageHierarchy

/-!
A layer program is a product of matrices whose entries are arbitrary
affine forms in the variables of that layer. Each layer occurs once.
The order may differ from the order in the target polynomial.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.LayerProgram
open MvPolynomial Finset

variable {K I Q R : Type} [Field K] [Fintype Q] [Fintype R] [DecidableEq R]

structure Labels (I Q R K : Type) where
  bias : Var I R → K
  weight : Var I R → Q × Q → K

def Labels.form (w : Labels I Q R K) (j : Var I R) : MvPolynomial (Var I Q) K :=
  C (w.bias j) + ∑ z, C (w.weight j z) * X (j.1,z)

def run (w : Labels I Q R K) (l : List I) (a b : R) : MvPolynomial (Var I Q) K :=
  bind₁ w.form (entry K l a b)

omit [Fintype R] [DecidableEq R] in
theorem form_cost (w : Labels I Q R K) (j : Var I R) :
    Formula (w.form j) (Fintype.card Q*Fintype.card Q*2+1) := by
  obtain ⟨_,tree,cost⟩ := Formula.sum (s := 1) univ
    (fun z => C (w.weight j z) * X (j.1,z))
    (fun _ _ => ⟨_,Tree.mul (.leaf (.inl ⟨_,rfl⟩)) (.leaf (.inr ⟨_,rfl⟩)),le_rfl⟩)
  rw [card_univ,Fintype.card_prod] at cost
  exact ⟨_,Tree.add (.leaf (.inl ⟨_,rfl⟩)) tree,by omega⟩

theorem run_cost (w : Labels I Q R K) (l : List I) (a b : R)
    (t : ℕ) (len : l.length ≤ 2^t) :
    Formula (run w l a b) ((Fintype.card Q*Fintype.card Q*2+2)*(2*Fintype.card R)^t) := by
  obtain ⟨s,tr,cost⟩ := balanced K l a b t len
  obtain ⟨j,tree,le⟩ := tr.substitute w.form (form_cost w)
  refine ⟨j,tree,le.trans ?_⟩
  have h := Nat.mul_le_mul_left (Fintype.card Q*Fintype.card Q*2+2) cost
  rw [Nat.mul_succ] at h
  apply le_trans _ h
  exact Nat.add_le_add_left (Nat.le_succ _) _

omit [Fintype R] [DecidableEq R] in
private theorem at_slot (w : Labels I Q R K) (i : I) (z : Q × Q) (u : R × R) :
    pderiv (i,z) (w.form (i,u)) = C (w.weight (i,u) z) := by
  classical
  rw [Labels.form,map_add,pderiv_C,zero_add,map_sum,sum_eq_single z]
  · rw [pderiv_C_mul,pderiv_X_self,mul_one]
  · intro y _ ne
    rw [pderiv_C_mul,pderiv_X_of_ne (fun eq => ne (congrArg Prod.snd eq)),mul_zero]
  · simp

omit [Fintype R] [DecidableEq R] in
private theorem off_slot (w : Labels I Q R K) (i j : I) (z : Q × Q) (u : R × R)
    (ne : i ≠ j) : pderiv (i,z) (w.form (j,u)) = 0 := by
  rw [Labels.form,map_add,pderiv_C,zero_add,map_sum]
  apply sum_eq_zero
  intro y _
  rw [pderiv_C_mul,pderiv_X_of_ne (fun eq => ne (congrArg Prod.fst eq.symm)),mul_zero]

private theorem absent (w : Labels I Q R K) (l : List I) (a b : R)
    (i : I) (z : Q × Q) (fresh : i ∉ l) :
    pderiv (i,z) (run w l a b) = 0 := by
  induction l generalizing b with
  | nil => rw [run,entry]; split <;> simp
  | cons j l ih =>
    rw [List.mem_cons, not_or] at fresh
    rw [run,entry,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro t _
    rw [map_mul,bind₁_X_right,pderiv_mul,off_slot _ _ _ _ _ fresh.1]
    have eq := ih t fresh.2
    rw [run] at eq
    rw [eq,zero_mul,mul_zero,add_zero]

def response (w : Labels I Q R K) (l : List I) (a b : R) (e : I → Q × Q) : K :=
  (run w l a b).coeff (Mixed.powers (l.map (pick e)))

theorem peel (w : Labels I Q R K) (i : I) (l : List I) (nd : (i::l).Nodup)
    (a b : R) (e : I → Q × Q) :
    response w (i::l) a b e =
      ∑ j, w.weight (i,j,b) (e i) * response w l a j e := by
  obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
  unfold response
  rw [← Mixed.read_coeff (pick e) _ (pick_nodup _ nd _), Mixed.read,
    Mixed.read_coeff (pick e) _ (pick_nodup _ rest _), pick,run,entry,map_sum,map_sum,coeff_sum]
  apply sum_congr rfl
  intro j _
  have zero := absent w l a j i (e i) fresh
  rw [run] at zero
  rw [map_mul,bind₁_X_right,pderiv_mul,zero,zero_mul,zero_add,at_slot,mul_comm,coeff_C_mul]
  rfl

def labels (K : Type) [Field K] (I : Type) (h : Q → R) : Labels I Q R K where
  bias _ := 0
  weight j z := if Compressed.pair h z = j.2 then 1 else 0

theorem compressed_eq (K : Type) [Field K] (h : Q → R) (l : List I) (a b : Q) :
    run (labels K I h) l (h a) (h b) = Compressed.product K h l a b := by
  have eq : (labels K I h).form = Compressed.bundle K h := by
    funext j
    simp [Labels.form,labels,Compressed.bundle,Finset.sum_filter,apply_ite,ite_mul]
  rw [run,eq]
  rfl

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.LayerProgram
