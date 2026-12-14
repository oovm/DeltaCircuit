import DeltaCircuitAlgebraicComplexity.ValiantSweepCompletionCount

/-! The partner is chosen before any diagonal values are supplied.
Only the wrong inputs are prescribed, with no edit budget. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype J] [Fintype Q] {a b : Q} {d m n t : ℕ}

def Unfillable (f : Ports Q d → K) (e : Side) (n : ℕ) : Prop :=
  ∀ h : Ports Q d → K, (∀ z, Off z → h z = f z) → Expensive h e n

theorem unfillable_pair {g : J → Ports Q d → K} {c : J → Side}
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z)
    (one : ∀ i, Separated (fun x y => g i (join (c i) x y)) 1)
    (root : ∀ i, c i 0 = true) (large : ∀ i, m ≤ (boundary (c i) d).card)
    (hd : m ≤ d) (pos : 1 ≤ n)
    (few : completionBudget (Fintype.card J) n < Fintype.card Q ^ m) :
    ∃ i j, i ≠ j ∧ Unfillable (g i * g j) (c i) n := by
  by_contra no
  have fill (i j : J) : ∃ (h : Ports Q d → K) (r : ℕ),
      (i = j → h = g i * g i) ∧ (∀ z, Off z → h z = g i z * g j z) ∧
      Separated (fun x y => h (join (c i) x y)) r ∧ r ≤ n := by
    by_cases ne : i = j
    · subst j
      exact ⟨g i * g i,1,fun _ => rfl,fun _ _ => rfl,(one i).mul (one i),pos⟩
    have fail : ¬ Unfillable (g i * g j) (c i) n := fun ok => no ⟨i,j,ne,ok⟩
    unfold Unfillable Expensive at fail
    push Not at fail
    obtain ⟨h,off,r,cost,cap⟩ := fail
    exact ⟨h,r,fun bad => (ne bad).elim,off,cost,cap⟩
  choose H r diag off cost cap using fill
  exact few.not_ge (completion_count eq one root large (fun i => diag i i rfl) off cost cap hd)

def UnfillableSource (g : Atom d t → Ports Q d → K) (m n : ℕ) : Prop :=
  ∃ i, ∀ e, Fits i e → e 0 = true → m ≤ (boundary e d).card →
    ∃ j, i ≠ j ∧ Unfillable (g i * g j) e n

theorem unfillable_source {g : Atom d t → Ports Q d → K} (pure : Pure g)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z)
    (hd : m ≤ d) (pos : 1 ≤ n)
    (few : completionBudget (Fintype.card (Atom d t)) n < Fintype.card Q ^ m) :
    UnfillableSource g m n := by
  by_contra no
  unfold UnfillableSource at no
  push Not at no
  choose c fits root large miss using no
  obtain ⟨i,j,ne,high⟩ := unfillable_pair eq (fun i => pure i (c i) (fits i)) root large hd pos few
  exact miss i j ne high

omit [Fintype Q] in
theorem unfillable_both {f : Ports Q d → K} {e : Side} (hard : Unfillable f e n) :
    Expensive f e n ∧ Expensive (wrongPart f) e n :=
  ⟨hard f (fun _ _ => rfl),hard (wrongPart f) (fun z bad => by simp [wrongPart,bad])⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
