import DeltaCircuitAlgebraicComplexity.ValiantFormulaLayer

/-!
Encode a shared Boolean assignment by one variable per bit. Each port
reads one such bit or a fixed zero on the boundary. At a vertex exactly
one local variable survives, including in characteristic two.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial Finset

theorem Formula.prod {σ K I : Type} [Field K] {s : ℕ}
    (A : Finset I) (f : I → MvPolynomial σ K)
    (h : ∀ i ∈ A, Formula (f i) s) : Formula (∏ i ∈ A, f i) (A.card * (s+1)) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact ⟨_,.leaf (.inl ⟨1,by simp⟩),Nat.zero_le _⟩
  | @insert i A hi ih =>
    obtain ⟨_,ti,ci⟩ := h i (mem_insert_self ..)
    obtain ⟨_,ta,ca⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul]
    exact ⟨_,ti.mul ta,by omega⟩

namespace LocalWitness
variable {V P W σ K : Type} [Fintype P] [Field K]

abbrev Wire (V P W : Type) := V → P → Option W
abbrev Label (V P : Type) := V × (P → Bool)

def value (e : W → Bool) : Option W → Bool
  | none => false
  | some i => e i

def literal (K : Type) [Field K] (σ : Type) (w : Option W) (b : Bool) :
    MvPolynomial (σ ⊕ W) K :=
  let x := match w with
    | none => 0
    | some i => X (.inr i)
  if b then x else 1 - x

def specialize (K : Type) [Field K] (σ : Type) (e : W → Bool) :
    MvPolynomial (σ ⊕ W) K →ₐ[K] MvPolynomial σ K :=
  bind₁ (Sum.elim X (fun i => C (if e i then 1 else 0)))

theorem literal_read (K : Type) [Field K] (σ : Type) (e : W → Bool) (w : Option W) (b : Bool) :
    specialize K σ e (literal K σ w b) = if b = value e w then 1 else 0 := by
  cases w with
  | none => cases b <;> simp [specialize,literal,value]
  | some i => cases h : e i <;> cases b <;> simp [specialize,literal,value,h]

theorem literal_cost (K : Type) [Field K] (σ : Type) (w : Option W) (b : Bool) :
    Formula (literal K σ w b) 1 := by
  let x : MvPolynomial (σ ⊕ W) K := match w with
    | none => 0
    | some i => X (.inr i)
  have atom : Atom x := by
    cases w with
    | none => exact .inl ⟨0,by simp [x]⟩
    | some i => exact .inr ⟨.inr i,by simp [x]⟩
  cases b
  · exact ⟨_,Tree.sub (.leaf (.inl ⟨1,by simp⟩)) (.leaf atom),le_rfl⟩
  · exact ⟨_,.leaf atom,Nat.zero_le _⟩

open scoped Classical in
def factor (K : Type) [Field K] (w : Wire V P W) (v : V) :
    MvPolynomial (Label V P ⊕ W) K :=
  ∑ z : P → Bool, X (.inl (v,z)) * ∏ p, literal K (Label V P) (w v p) (z p)

theorem factor_read (K : Type) [Field K] (w : Wire V P W) (v : V) (e : W → Bool) :
    specialize K _ e (factor K w v) = X (v,value e ∘ w v) := by
  classical
  rw [factor,map_sum,sum_eq_single_of_mem (value e ∘ w v) (mem_univ _)]
  · rw [map_mul,map_prod]
    simp only [literal_read,Function.comp_apply]
    simp [specialize]
  · intro z _ ne
    obtain ⟨p,hp⟩ := Function.ne_iff.mp ne
    change z p ≠ value e (w v p) at hp
    rw [map_mul,map_prod,prod_eq_zero (mem_univ p) (by rw [literal_read,ite_eq_right hp]),mul_zero]

theorem factor_cost (K : Type) [Field K] (w : Wire V P W) (v : V) :
    Formula (factor K w v) (2^Fintype.card P * (Fintype.card P * 2 + 2)) := by
  classical
  have h := Formula.sum (s := Fintype.card P * 2 + 1) univ (fun z : P → Bool =>
    X (.inl (v,z)) * ∏ p, literal K (Label V P) (w v p) (z p)) (by
      intro z _
      obtain ⟨_,tr,c⟩ := Formula.prod univ (fun p => literal K (Label V P) (w v p) (z p))
        (fun p _ => literal_cost K _ _ _)
      rw [card_univ] at c
      exact ⟨_,Tree.mul (.leaf (.inr ⟨_,rfl⟩)) tr,by omega⟩)
  simpa [factor,Fintype.card_fun] using h

end LocalWitness
end DeltaCircuit.AlgebraicComplexity.Valiant
