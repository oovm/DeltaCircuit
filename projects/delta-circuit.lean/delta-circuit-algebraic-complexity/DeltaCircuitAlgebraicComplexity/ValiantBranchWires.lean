import DeltaCircuitAlgebraicComplexity.ValiantBranchDecompose
import DeltaCircuitAlgebraicComplexity.ValiantSweepWideExact

/-! One equality-table question for arbitrary endpoint cuts, including all path cuts. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open MvPolynomial Finset
open scoped Classical

variable {E V σ K Q : Type} [Field K] {b m w : ℕ}

abbrev Ends (E Q : Type) := (E → Q) × (E → Q)

def splice (c : Ends E Bool) (x y : Ends E Q) : Ends E Q :=
  (fun e => if c.1 e then y.1 e else x.1 e,
   fun e => if c.2 e then y.2 e else x.2 e)

def crossings [Fintype E] (c : Ends E Bool) :=
  (univ.filter fun e => c.1 e ≠ c.2 e).card

def agree (K : Type) [Field K] (x : Ends E Q) : K := if x.1 = x.2 then 1 else 0

/-- The sides of the two ends of each wire may be chosen independently.
All subtotals have to add up on every assignment of all endpoints. -/
def WireSum (K E : Type) [Field K] [Fintype E] (m w b : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → Ends E Bool)
    (g : I → Ends E (Fin w) → K) (r : I → ℕ),
    (∀ i, m ≤ crossings (c i)) ∧
    (∀ i, Separated (fun x y => g i (splice (c i) x y)) (r i)) ∧
    (∀ z, agree K z = ∑ i, g i z) ∧ (∑ i, r i) ≤ b

/-- The crossing threshold is chosen before the number of wires.
Only the required alphabet size may depend on that number. -/
def WireBound (K : Type) [Field K] : Prop :=
  ∀ p : ℕ, ∃ m : ℕ, p ≤ m ∧ ∀ (E : Type) [Fintype E], ∃ W : ℕ,
    ∀ w > W, ∀ b, WireSum K E m w b → w^p ≤ b

open Chain Chain.Sweep Chain.Live

theorem wireSum_of_expansion {d p : ℕ} (h : CutExpansion K d m w p) :
    ∃ b < w^p, WireSum K (Fin d) m w b := by
  obtain ⟨F,r,eq,cheap,low⟩ := h
  let c (i : Directions d m) : Ends (Fin d) Bool :=
    (fun j => routeSide i.val j.val,fun j => routeSide i.val (j.val+1))
  refine ⟨_,cheap,Directions d m,inferInstance,c,F,r,?_,low,?_,le_rfl⟩
  · intro i
    change m ≤ (across d (routeSide i.val)).card
    rw [across_card]
    exact i.property
  · intro z
    unfold agree
    by_cases hz : z.1 = z.2 <;> simpa only [hz,↓reduceIte] using eq z

theorem WireBound.formulas (hard : WireBound K) : VF K ⊂ VBP K := by
  apply separation_of_cut_expansion K
  intro p
  obtain ⟨m,le,all⟩ := hard p
  obtain ⟨W,cost⟩ := all (Fin (2^m))
  refine ⟨m,2^m,W,le,by omega,?_⟩
  intro w hw h
  obtain ⟨b,tiny,f⟩ := wireSum_of_expansion h
  exact (not_lt_of_ge (cost w hw b f)) tiny

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
