import DeltaCircuit.FiniteTests
import Mathlib.Data.Finset.Lattice.Fold

/-! The finite bound is sharp. Infinitely many free choices may also
leave an unattainable target indistinguishable by every finite test. -/

namespace DeltaCircuit.Budget

variable {I : Type*}

def freeChoice (_ : I) (k : ℕ) (_ : I) := k = 0

def exceptOne [DecidableEq I] (s e : I) : Bool := decide (s ≠ e)

theorem choice_run (a b : I) : Run freeChoice a b 0 :=
  Run.extend (k := 0) Run.initial (show freeChoice a 0 b from rfl)

/-- With r possible outputs each failing at one distinct coordinate,
every rejecting test family must contain all r coordinates. -/
theorem sharp_finite_tests [Fintype I] [DecidableEq I] (start : I) (tests : Finset I) :
    (∃ p, Witness freeChoice start (passes exceptOne (fun _ => true) tests) 0 p) ↔
      tests = Finset.univ := by
  rw [← exclusion_iff_witness]
  constructor
  · intro out
    apply Finset.eq_univ_of_forall
    intro s
    by_contra miss
    refine out ⟨s,0,choice_run _ _,?_,le_rfl⟩
    intro e he
    exact decide_eq_true (fun eq => miss (eq ▸ he))
  · rintro rfl ⟨s,_,_,pass,_⟩
    simpa [exceptOne] using pass s (Finset.mem_univ _)

theorem distinct_exceptions [DecidableEq I] : Function.Injective (exceptOne (I := I)) := by
  intro s t same
  by_contra ne
  have h := congrFun same t
  simp [exceptOne,ne] at h

def prefixAnswer (s e : ℕ) : Bool := decide (e < s)

theorem prefix_excluded :
    ¬ Achievable freeChoice 0 (fun s => prefixAnswer s = fun _ => true) 0 := by
  rintro ⟨s,_,_,done,_⟩
  simpa [prefixAnswer] using congrFun done s

theorem prefix_passes (tests : Finset ℕ) :
    Achievable freeChoice 0 (passes prefixAnswer (fun _ => true) tests) 0 := by
  refine ⟨tests.sup id + 1,0,choice_run _ _,?_,le_rfl⟩
  intro i hi
  exact decide_eq_true (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))

theorem prefix_not_closed : ¬ IsClosed (responses freeChoice 0 0 prefixAnswer) := by
  intro closed
  obtain ⟨tests,p,cert⟩ := closed_iff_finite_tests.mp closed (fun _ => true) prefix_excluded
  exact cert.excludes (prefix_passes tests)

end DeltaCircuit.Budget
