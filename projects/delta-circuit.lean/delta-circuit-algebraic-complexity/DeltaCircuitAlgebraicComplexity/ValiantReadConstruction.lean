import DeltaCircuitAlgebraicComplexity.ValiantReadTransition
import DeltaCircuitAlgebraicComplexity.ValiantBalancedProduct

/-! Build formulas while retaining the exact occurrence count of a designated
layer. Adding a family of subtrees adds the ledgers pointwise. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

variable {σ K I Q A : Type} [Field K] [Fintype Q] [DecidableEq Q]

def Build (p : MvPolynomial σ K) (r : σ → ℕ) := ∃ s, Ledger p s r

theorem Build.mul {p q : MvPolynomial σ K} {r v : σ → ℕ} (a : Build p r) (b : Build q v) :
    Build (p*q) (r+v) :=
  ⟨_,a.choose_spec.mul b.choose_spec⟩

theorem Build.sum (S : Finset A) (p : A → MvPolynomial σ K) (r : A → σ → ℕ)
    (ok : ∀ i, Build (p i) (r i)) :
    Build (∑ i ∈ S, p i) (fun x => ∑ i ∈ S, r i x) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    change Build 0 (0 : σ → ℕ)
    exact ⟨0,by simpa using (Ledger.scalar (σ := σ) (0 : K))⟩
  | @insert i S hi ih =>
    rw [sum_insert hi]
    simp only [sum_insert hi]
    exact ⟨_,(ok i).choose_spec.add ih.choose_spec⟩

def indicator (x : σ) (y : σ) : ℕ := if y = x then 1 else 0

theorem atom (K : Type) [Field K] (x : σ) : Build (X x : MvPolynomial σ K) (indicator x) :=
  ⟨_,.var x⟩

theorem build_away (K : Type) [Field K] (l : List I) (a b : Q) :
    ∃ r, Build (entry K l a b) r ∧ ∀ x, x.1 ∉ l → r x = 0 := by
  induction l generalizing b with
  | nil =>
    refine ⟨0,?_,fun _ _ => rfl⟩
    rw [entry]
    split
    · exact ⟨_,by simpa using (Ledger.scalar (σ := Var I Q) (1 : K))⟩
    · exact ⟨_,by simpa using (Ledger.scalar (σ := Var I Q) (0 : K))⟩
  | cons i l ih =>
    choose r ok away using ih
    rw [entry]
    refine ⟨_,Build.sum univ _ (fun j => r j + indicator (i,j,b))
      (fun j => (ok j).mul (atom K (i,j,b))),?_⟩
    intro x hx
    rw [List.mem_cons,not_or] at hx
    have ne (j) : x ≠ (i,j,b) := fun he => hx.1 (congrArg Prod.fst he)
    simp [indicator,ne,fun j => away j x hx.2]

theorem front (K : Type) [Field K] (i : I) (l : List I) (a b : Q) (fresh : i ∉ l) :
    ∃ r, Build (entry K (i::l) a b) r ∧
      (∀ u v, r (i,u,v) = if v = b then 1 else 0) ∧
      ∀ x, x.1 ∉ i::l → r x = 0 := by
  choose r ok away using fun j => build_away K l a j
  rw [entry]
  refine ⟨_,Build.sum univ _ (fun j => r j + indicator (i,j,b))
    (fun j => (ok j).mul (atom K (i,j,b))),?_,?_⟩
  · intro u v
    simp only [Pi.add_apply,fun j => away j (i,u,v) fresh,zero_add]
    by_cases h : v = b <;> simp [indicator,h]
  · intro x hx
    rw [List.mem_cons,not_or] at hx
    have ne (j) : x ≠ (i,j,b) := fun he => hx.1 (congrArg Prod.fst he)
    simp [indicator,ne,fun j => away j x hx.2]

theorem back (K : Type) [Field K] (i : I) (l : List I) (a b : Q) (fresh : i ∉ l) :
    ∃ r, Build (entry K (l++[i]) a b) r ∧
      (∀ u v, r (i,u,v) = if u = a then 1 else 0) ∧
      ∀ x, x.1 ∉ l++[i] → r x = 0 := by
  choose r ok away using fun j => build_away K l j b
  rw [entry_append]
  have eq (j : Q) : entry K [i] a j = X (i,a,j) := by simp [entry]
  simp_rw [eq]
  refine ⟨_,Build.sum univ _ (fun j => indicator (i,a,j) + r j)
    (fun j => (atom K (i,a,j)).mul (ok j)),?_,?_⟩
  · intro u v
    simp only [Pi.add_apply,fun j => away j (i,u,v) fresh,add_zero]
    by_cases h : u = a <;> simp [indicator,h]
  · intro x hx
    simp only [List.mem_append,List.mem_singleton,not_or] at hx
    have ne (j) : x ≠ (i,a,j) := fun he => hx.2 (congrArg Prod.fst he)
    simp [indicator,ne,fun j => away j x hx.1]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
