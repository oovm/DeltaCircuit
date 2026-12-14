import DeltaCircuitAlgebraicComplexity.ValiantBalancedProduct
import DeltaCircuitAlgebraicComplexity.ValiantChainAddresses

/-!
Replace each matrix entry of a smaller chain by the sum of all original
variables with that pair of state labels. All genuine paths survive.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Compressed
open MvPolynomial Finset

variable {Q R I K : Type} [Field K] [Fintype Q] [Fintype R] [DecidableEq R]

def pair (h : Q → R) (z : Q × Q) := (h z.1,h z.2)

def bundle (K : Type) [Field K] (h : Q → R) (j : Var I R) : MvPolynomial (Var I Q) K :=
  ∑ z ∈ (univ : Finset (Q × Q)).filter (fun z => pair h z = j.2), X (j.1,z)

def product (K : Type) [Field K] (h : Q → R) (l : List I) (a b : Q) :=
  bind₁ (bundle K h) (entry K l (h a) (h b))

omit [Fintype R] in
theorem bundle_formula (K : Type) [Field K] (h : Q → R) (j : Var I R) :
    Formula (bundle K h j) (Fintype.card Q * Fintype.card Q) := by
  obtain ⟨s,tr,c⟩ := Formula.sum (s := 0) (univ.filter fun z => pair h z = j.2)
    (fun z => (X (j.1,z) : MvPolynomial (Var I Q) K))
    (fun _ _ => ⟨0,.leaf (.inr ⟨_,rfl⟩),le_rfl⟩)
  refine ⟨s,tr,c.trans ?_⟩
  rw [zero_add, mul_one, ← Fintype.card_prod]
  exact card_le_univ _

theorem binary (K : Type) [Field K] (h : Q → Fin 2) (l : List I) (a b : Q) :
    Formula (product K h l a b)
      ((Fintype.card Q*Fintype.card Q+1)*(4*(l.length+1)^2)+Fintype.card Q*Fintype.card Q) := by
  obtain ⟨s,tr,le⟩ := width_two K l (h a) (h b)
  obtain ⟨j,t,c⟩ := tr.substitute _ (bundle_formula K h)
  exact ⟨j,t,c.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)⟩

omit [Fintype R] in
private theorem bundle_deriv (K : Type) [Field K] (h : Q → R) (i : I) (z : Q × Q) (u : R × R) :
    pderiv (i,z) (bundle K h (i,u)) = if pair h z = u then 1 else 0 := by
  classical
  rw [bundle,map_sum]
  by_cases eq : pair h z = u
  · rw [Finset.sum_eq_single_of_mem z (mem_filter.mpr ⟨mem_univ _,eq⟩),
      pderiv_X_self,ite_eq_left eq]
    intro y _ ne
    exact pderiv_X_of_ne (fun e => ne (congrArg Prod.snd e))
  · rw [ite_eq_right eq]
    apply Finset.sum_eq_zero
    intro y hy
    exact pderiv_X_of_ne fun e => eq ((congrArg (pair h) (show y = z from congrArg Prod.snd e)).symm.trans
      (mem_filter.mp hy).2)

omit [Fintype R] in
private theorem other_deriv (K : Type) [Field K] (h : Q → R) (i j : I)
    (z : Q × Q) (u : R × R) (ne : i ≠ j) : pderiv (i,z) (bundle K h (j,u)) = 0 := by
  rw [bundle,map_sum]
  exact Finset.sum_eq_zero fun y _ => pderiv_X_of_ne fun eq => ne (congrArg Prod.fst eq.symm)

private theorem absent (K : Type) [Field K] (h : Q → R) (l : List I) (a b : R)
    (i : I) (z : Q × Q) (fresh : i ∉ l) :
    pderiv (i,z) (bind₁ (bundle K h) (entry K l a b)) = 0 := by
  induction l generalizing b with
  | nil => rw [entry]; split <;> simp
  | cons j l ih =>
    rw [List.mem_cons, not_or] at fresh
    rw [entry,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro t _
    rw [map_mul, bind₁_X_right, pderiv_mul, ih _ fresh.2, other_deriv _ _ _ _ _ _ fresh.1]
    simp

open scoped Classical in
theorem read (K : Type) [Field K] (h : Q → R) (l : List I) (nd : l.Nodup)
    (a b : R) (e : I → Q × Q) :
    Mixed.read (pick e) l (bind₁ (bundle K h) (entry K l a b)) =
      if wires (pair h ∘ e) l a b then 1 else 0 := by
  classical
  induction l generalizing b with
  | nil => rw [entry,wires]; split <;> simp [Mixed.read]
  | cons i l ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [Mixed.read, pick, entry,map_sum,map_sum,wires]
    simp only [map_mul,bind₁_X_right,pderiv_mul,absent K h l a _ i _ fresh,zero_mul,
      zero_add,bundle_deriv,Function.comp_apply]
    by_cases last : (pair h (e i)).2 = b
    · rw [Finset.sum_eq_single (pair h (e i)).1]
      · have eq : pair h (e i) = ((pair h (e i)).1,b) := Prod.ext rfl last
        rw [ite_eq_left eq,mul_one,ih rest]
        simp [last]
      · intro u _ ne
        rw [ite_eq_right (fun eq => ne (congrArg Prod.fst eq.symm)),mul_zero]
      · simp
    · rw [Finset.sum_eq_zero, Mixed.read_zero, ite_eq_right (fun ok => last ok.1)]
      intro u _
      rw [ite_eq_right (fun eq => last (congrArg Prod.snd eq)),mul_zero]

open scoped Classical in
theorem coefficient (K : Type) [Field K] (h : Q → R) (l : List I) (nd : l.Nodup)
    (a b : Q) (e : I → Q × Q) :
    (product K h l a b).coeff (Mixed.powers (l.map (pick e))) =
      if wires (pair h ∘ e) l (h a) (h b) then 1 else 0 := by
  rw [← Mixed.read_coeff (pick e) l (pick_nodup l nd e)]
  exact read K h l nd _ _ e

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Compressed
