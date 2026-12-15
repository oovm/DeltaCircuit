import DeltaCircuit.BudgetWitness
import Mathlib.Topology.Constructions

/-! A single terminal state must meet the entire specification.
Finite tests characterize exclusion exactly when the attainable
response functions form a closed set in the pointwise topology. -/

namespace DeltaCircuit.Budget

variable {S E Y : Type*} {edge : S → ℕ → S → Prop} {start : S} {b : ℕ}
  {answer : S → E → Y} {target : E → Y}

def responses (edge : S → ℕ → S → Prop) (start : S) (b : ℕ) (answer : S → E → Y) :
    Set (E → Y) :=
  {y | Achievable edge start (fun s => answer s = y) b}

def passes (answer : S → E → Y) (target : E → Y) (tests : Finset E) (s : S) : Prop :=
  ∀ e ∈ tests, answer s e = target e

theorem finite_test_iff (tests : Finset E) :
    (∃ p, Witness edge start (passes answer target tests) b p) ↔
      ∀ y ∈ responses edge start b answer, ¬ ∀ i ∈ tests, y i = target i := by
  rw [← exclusion_iff_witness]
  constructor
  · rintro out y ⟨s,n,run,rfl,le⟩ good
    exact out ⟨s,n,run,good,le⟩
  · rintro out ⟨s,n,run,good,le⟩
    exact out (answer s) ⟨s,n,run,rfl,le⟩ good

/-- The equivalence concerns all targets at one fixed budget. Each
finite certificate may depend on both the target and the budget. -/
theorem closed_iff_finite_tests [TopologicalSpace Y] [DiscreteTopology Y] :
    IsClosed (responses edge start b answer) ↔
      ∀ target : E → Y, ¬ Achievable edge start (fun s => answer s = target) b →
        ∃ tests : Finset E, ∃ p, Witness edge start (passes answer target tests) b p := by
  rw [← isOpen_compl_iff, isOpen_pi_iff]
  constructor
  · intro h x out
    obtain ⟨I,u,openAt,sub⟩ := h x out
    refine ⟨I,(finite_test_iff I).mpr ?_⟩
    intro y hy eq
    apply (sub (a := y) ?_) hy
    intro i hi
    rw [eq i hi]
    exact (openAt i hi).2
  · intro h x out
    obtain ⟨I,cert⟩ := h x out
    refine ⟨I,fun i => {x i},fun i _ => ⟨isOpen_discrete _,rfl⟩,?_⟩
    intro y hy mem
    exact (finite_test_iff I).mp cert y mem (fun i hi => hy i hi)

/-- A finite set of attainable behaviors suffices even with unboundedly
many programs or tests. One failing test per behavior always suffices. -/
theorem tests_of_finite_responses
    (rows : (responses edge start b answer).Finite)
    (out : ¬ Achievable edge start (fun s => answer s = target) b) :
    ∃ tests : Finset E, tests.card ≤ rows.toFinset.card ∧
      ∃ p, Witness edge start (passes answer target tests) b p := by
  classical
  have bad (y : ↥rows.toFinset) : ∃ i, y.val i ≠ target i := by
    by_contra! same
    have member := rows.mem_toFinset.mp y.property
    rw [show y.val = target from funext same] at member
    exact out member
  choose test fail using bad
  refine ⟨Finset.univ.image test,Finset.card_image_le.trans (by simp),
    (finite_test_iff _).mpr ?_⟩
  intro y mem all
  let z : ↥rows.toFinset := ⟨y,rows.mem_toFinset.mpr mem⟩
  exact fail z (all (test z) (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩))

end DeltaCircuit.Budget
