import DeltaCircuitAlgebraicComplexity.ValiantSweepChoiceTree

/-! Reconstruction charges actual leaves. Different summands can use
unrelated orientations and unrelated values on the legal inputs. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep.ChoiceTree
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] {d n : ℕ} {c : Side} {T : ChoiceTree}
  {f : Ports Q d → K} {g : J → Ports Q d → K} {φ : Ports Q d → Ports Q d}

def budget (x : ℕ) : ChoiceTree → ℕ
  | leaf => x
  | fork _ l r => branchBudget (budget x l) (budget x r)

theorem leaves_pos (T : ChoiceTree) : 0 < T.leaves := by
  induction T with
  | leaf => exact Nat.zero_lt_one
  | fork e l r hl hr => rw [leaves]; omega

theorem budget_eq (T : ChoiceTree) (x : ℕ) :
    budget x T = 9^(T.leaves-1) * x^T.leaves := by
  induction T with
  | leaf => simp [leaves,budget]
  | fork e l r hl hr =>
    have cnt : l.leaves + r.leaves - 1 = (l.leaves - 1 + (r.leaves - 1)) + 1 := by
      have := leaves_pos l
      have := leaves_pos r
      omega
    rw [budget,hl,hr,leaves,cnt,pow_succ,pow_add,pow_add]
    unfold branchBudget
    ring

def hasReading (c : Side) (T : ChoiceTree) (n : ℕ) (f : Ports Q d → K) :=
  ∃ v, directions c T v ∧ Readable v n f

theorem rebuild (a : Q) (S : Finset J)
    (one : accepts (fun e => Separated (cutTable e f) 1) T)
    (same : ∀ z, Off z → subtotal g S z = f z)
    (keep : KeepsJoins φ) (low : ∀ k ∈ S, hasReading c T n (g k ∘ φ)) :
    FillsAt c (budget (S.card*n) T) φ f := by
  induction T generalizing φ with
  | leaf =>
    have cost (k) (hk : k ∈ S) : Readable c n (g k ∘ φ) := by
      obtain ⟨v,hv,rep⟩ := low k hk
      exact leaf_read rep hv
    exact ⟨_,read_batch (f := fun k => g k ∘ φ) S cost,fun z hz => same (φ z) hz⟩
  | fork e l r il ir =>
    rw [accepts] at one
    rw [budget]
    apply fill_from_branches a keep one.1
    · intro b
      apply il one.2.1 (keep_freeze keep e b).1
      intro k hk
      obtain ⟨v,hv,rep⟩ := low k hk
      rw [directions] at hv
      obtain ⟨u,w,hu,_,rfl⟩ := hv
      exact ⟨u,hu,(branch_read e u w b rep).1⟩
    · intro b
      apply ir one.2.2 (keep_freeze keep e b).2
      intro k hk
      obtain ⟨v,hv,rep⟩ := low k hk
      rw [directions] at hv
      obtain ⟨u,w,_,hw,rfl⟩ := hv
      exact ⟨w,hw,(branch_read e u w b rep).2⟩

theorem resists (a : Q) (S : Finset J)
    (one : accepts (fun e => Separated (cutTable e f) 1) T)
    (same : ∀ z, Off z → subtotal g S z = f z)
    (hard : Unfillable f c (budget (S.card*n) T)) :
    ∃ k ∈ S, ∀ v, directions c T v → Unfillable (g k) v n := by
  by_contra no
  have pick (k) (hk : k ∈ S) :
      ∃ h, hasReading c T n h ∧ ∀ z, Off z → h z = g k z := by
    have miss : ¬ ∀ v, directions c T v → Unfillable (g k) v n := fun h => no ⟨k,hk,h⟩
    unfold Unfillable Expensive at miss
    push Not at miss
    obtain ⟨v,hv,h,agree,r,rep,le⟩ := miss
    exact ⟨h,⟨v,hv,r,le,rep⟩,agree⟩
  choose! H cost agree using pick
  have eq (z) (hz : Off z) : subtotal H S z = f z :=
    (sum_congr rfl fun k hk => agree k hk z hz).trans (same z hz)
  obtain ⟨u,⟨r,le,rep⟩,ok⟩ := rebuild (φ := id) a S one eq (fun _ _ _ => rfl) cost
  exact le.not_gt (hard u ok r rep)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep.ChoiceTree
