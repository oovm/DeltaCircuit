import DeltaCircuitAlgebraicComplexity.ValiantBudget
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-! Nonuniform families and the cost of recovering them from a chosen
sequence of translations. The budget constants cannot depend on the index. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial

variable {K : Type} [Field K]

structure Family (K : Type) [Field K] where
  vars : ℕ → Type
  finite : ∀ n, Fintype (vars n)
  poly : ∀ n, MvPolynomial (vars n) K

attribute [instance] Family.finite

def Bounded (f : ℕ → ℕ) : Prop := ∃ a d : ℕ, ∀ n, f n ≤ a * (n+1)^d

def Admissible (p : Family K) : Prop :=
  Bounded (fun n => Fintype.card (p.vars n)) ∧ Bounded (fun n => (p.poly n).totalDegree)

abbrev Measure (K : Type) [Field K] := {σ : Type} → MvPolynomial σ K → ℕ → Prop

def Small (cost : Measure K) (p : Family K) : Prop :=
  ∃ a d : ℕ, ∀ n, cost (p.poly n) (a * (n+1)^d)

def VF (K : Type) [Field K] : Set (Family K) := {p | Admissible p ∧ Small Formula p}
def VBP (K : Type) [Field K] : Set (Family K) :=
  {p | Admissible p ∧ Small (Computes .branch) p}
def VP (K : Type) [Field K] : Set (Family K) :=
  {p | Admissible p ∧ Small (Computes .circuit) p}

open scoped Classical in
def booleanSum {σ W : Type} [Fintype W] (q : MvPolynomial (σ ⊕ W) K) : MvPolynomial σ K :=
  ∑ e : W → Bool, bind₁ (Sum.elim X (fun i => C (if e i then 1 else 0))) q

def VNP (K : Type) [Field K] : Set (Family K) :=
  {p | Admissible p ∧ ∃ (W : ℕ → Type) (_ : ∀ n, Fintype (W n))
    (q : ∀ n, MvPolynomial (p.vars n ⊕ W n) K),
    Bounded (fun n => Fintype.card (W n)) ∧
    (⟨fun n => p.vars n ⊕ W n, fun _ => inferInstance, q⟩ : Family K) ∈ VP K ∧
    ∀ n, booleanSum (q n) = p.poly n}

theorem Computes.weaken {m : Mode} {σ : Type} {p : MvPolynomial σ K} {s t : ℕ}
    (h : Computes m p s) (le : s ≤ t) : Computes m p t := by
  obtain ⟨S, i, run, out, hi⟩ := h
  exact ⟨S, i, run, out, hi.trans le⟩

private theorem budget_add (a d n : ℕ) :
    a * (n+1)^d + 1 ≤ (a+1) * (n+1)^d := by
  rw [Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.one_le_pow _ _ (Nat.succ_pos _)) _

theorem vf_subset_vbp : VF K ⊆ VBP K := by
  rintro p ⟨adm, a, d, h⟩
  refine ⟨adm, 2*a+1, d, fun n => (h n).toBranch.weaken ?_⟩
  rw [← Nat.mul_assoc]
  exact budget_add _ _ _

theorem vbp_subset_vp : VBP K ⊆ VP K := by
  rintro p ⟨adm, a, d, h⟩
  exact ⟨adm, a, d, fun n => branch_to_circuit (h n)⟩

theorem vp_subset_vnp : VP K ⊆ VNP K := by
  rintro p ⟨⟨vars, deg⟩, a, d, h⟩
  let q : ∀ n, MvPolynomial (p.vars n ⊕ Empty) K := fun n => rename Sum.inl (p.poly n)
  refine ⟨⟨vars, deg⟩, fun _ => Empty, fun _ => inferInstance, q, ?_, ⟨⟨?_, ?_⟩, a, d, ?_⟩, ?_⟩
  · exact ⟨0, 0, fun n => by simp⟩
  · change Bounded (fun n => Fintype.card (p.vars n ⊕ Empty))
    simpa using vars
  · obtain ⟨b, j, hd⟩ := deg
    refine ⟨b, j, fun n => ?_⟩
    exact (totalDegree_rename_le Sum.inl (p.poly n)).trans (hd n)
  · intro n
    have hu : Simple (fun i : p.vars n => (X (Sum.inl i) : MvPolynomial (p.vars n ⊕ Empty) K)) :=
      fun i => .inr ⟨_, rfl⟩
    have r := (h n).project hu
    have eq : (bind₁ (fun i : p.vars n => X (Sum.inl i)) : MvPolynomial (p.vars n) K →ₐ[K] MvPolynomial (p.vars n ⊕ Empty) K) = rename Sum.inl := by
      apply algHom_ext
      intro i
      simp
    rw [eq] at r
    exact r
  · intro n
    simp [booleanSum, q, bind₁_rename, Function.comp_def, bind₁_X_left]

def liftedResponse (p : Family K) (v : ∀ n, Pair (Pair (p.vars n)) → K) : Family K where
  vars n := Pair (Pair (p.vars n))
  finite _ := inferInstance
  poly n := response (double (probe (p.poly n))) (v n)

variable {p : Family K} {v : ∀ n, Pair (Pair (p.vars n)) → K}

theorem vf_of_every_response (hp : Admissible p)
    (zero : ∀ n, eval (0 : p.vars n → K) (p.poly n) = 0) (nz : ∀ n, v n ≠ 0)
    (h : liftedResponse p v ∈ VF K) : p ∈ VF K := by
  obtain ⟨_, a, d, h⟩ := h
  refine ⟨hp, a+1, d, fun n => ?_⟩
  obtain ⟨j, tr, cost⟩ := formula_of_response (zero n) (nz n) (h n)
  exact ⟨j, tr, cost.trans (budget_add a d n)⟩

theorem small_of_every_response {m : Mode}
    (zero : ∀ n, eval (0 : p.vars n → K) (p.poly n) = 0) (nz : ∀ n, v n ≠ 0)
    (h : Small (Computes m) (liftedResponse p v)) : Small (Computes m) p := by
  obtain ⟨a, d, h⟩ := h
  exact ⟨a+1, d, fun n =>
    (computes_of_response (zero n) (nz n) (h n)).weaken (budget_add a d n)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant
