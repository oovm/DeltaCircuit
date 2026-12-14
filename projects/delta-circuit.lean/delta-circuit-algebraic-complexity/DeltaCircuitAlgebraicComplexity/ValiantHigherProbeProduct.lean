import DeltaCircuitAlgebraicComplexity.ValiantBlockRead
import DeltaCircuitAlgebraicComplexity.ValiantLocalWitness
import DeltaCircuitAlgebraicComplexity.ValiantProbeCover

/-! A single product of inner products answers every orientation of a
higher-order diagonal test. The orientation of each pair can be chosen
after the formula is fixed. No repeated differentiation is needed. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.HigherProbe
open MvPolynomial Finset BlockRead

variable {I A K : Type} [Field K] [Fintype I] [Fintype A] [DecidableEq A]

abbrev Vars (I A : Type) := Bool × I × A

def paired (K I A : Type) [Field K] [Fintype I] [Fintype A] : MvPolynomial (Vars I A) K :=
  ∏ i : I, ∑ a : A, X (false,i,a) * X (true,i,a)

theorem small (K I A : Type) [Field K] [Fintype I] [Fintype A] :
    Formula (paired K I A) (Fintype.card I * (Fintype.card A * 2 + 1)) := by
  unfold paired
  rw [← card_univ (α := I),← card_univ (α := A)]
  apply Formula.prod
  intro i _
  apply Formula.sum (s := 1)
  exact fun a _ => ⟨_,Tree.mul (.leaf (.inr ⟨_,rfl⟩)) (.leaf (.inr ⟨_,rfl⟩)),le_rfl⟩

/-- One side of every pair gets a scalar sample. Give the other side
formal perturbation variables, independently of the scalar samples. -/
def sample (o : I → Bool) (z : I → A) (x : Vars I A) : MvPolynomial (I × A) K :=
  if x.1 = o x.2.1 then C (unit z x.2) else X x.2

omit [Fintype I] [Fintype A] in
theorem both (o : I → Bool) (z : I → A) (i : I) (a : A) :
    sample (K := K) o z (false,i,a) * sample o z (true,i,a) =
      if z i = a then X (i,a) else 0 := by
  cases h : o i <;> by_cases e : z i = a <;> simp [sample,unit,h,e]

theorem output (o : I → Bool) (z : I → A) :
    bind₁ (sample o z) (paired K I A) = monomial (index z) 1 := by
  rw [paired,map_prod,index,monomial_sum_one]
  apply prod_congr rfl
  intro i _
  simp only [map_sum,map_mul,bind₁_X_right,both]
  simp
  rfl

variable [DecidableEq I]

theorem diagonal (o : I → Bool) (z w : I → A) :
    (bind₁ (sample o z) (paired K I A)).coeff (index w) = if z = w then 1 else 0 := by
  rw [output,coeff_monomial]
  have inj : Function.Injective (index (I := I) (A := A)) := by
    intro x y h
    funext i
    have hz := congrArg (fun d : I × A →₀ ℕ => d (i,y i)) h
    simpa [exponent] using hz
  simp [inj.eq_iff]

def table (p : MvPolynomial (Vars I A) K) (o : I → Bool) : Matrix (I → A) (I → A) K :=
  Matrix.of fun z w => (bind₁ (sample o z) p).coeff (index w)

theorem full (K : Type) [Field K] (o : I → Bool) :
    (table (paired K I A) o).rank = Fintype.card A ^ Fintype.card I := by
  have e : table (paired K I A) o = 1 := by
    ext z w
    simp [table,diagonal,Matrix.one_apply]
  rw [e,Matrix.rank_one,Fintype.card_fun]

end DeltaCircuit.AlgebraicComplexity.Valiant.HigherProbe
