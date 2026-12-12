import DeltaCircuitAlgebraicComplexity.ValiantPrefixLower

/-! A tree can be charged on any one of the chain's prefix cuts. All
occurrences choosing the same cut are tested as a single batch. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Prefix
open Mixed

theorem regroup {A B M : Type} [Fintype B] [DecidableEq B] [AddCommMonoid M]
    (xs : List A) (s : A → B) (f : A → M) :
    (xs.map f).sum =
      ∑ i, ((xs.filter (fun x => decide (s x = i))).map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have step (i : B) :
        (((x :: xs).filter (fun y => decide (s y = i))).map f).sum =
          (if s x = i then f x else 0) +
          ((xs.filter (fun y => decide (s y = i))).map f).sum := by
      by_cases h : s x = i <;> simp [h]
    simp_rw [step, Finset.sum_add_distrib]
    rw [List.map_cons, List.sum_cons, ih]
    simp

variable {K Q : Type} [Field K] [Fintype Q] {h d : ℕ}

def batch (s : Group ℕ Q K → Fin d) (gs : List (Group ℕ Q K)) (i : Fin d) :=
  gs.filter (fun g => decide (s g = i))

theorem batch_lower (a b : Q) (gs : List (Group ℕ Q K))
    (ok : ∀ g ∈ gs, AdmissibleGroup (List.range (d+1)) h g.tree)
    (eq : ∀ e, target K (List.range (d+1)) a b e =
      (gs.map fun g => g.table (List.range (d+1)) e).sum)
    (s : Group ℕ Q K → Fin d) :
    ∃ i, Fintype.card Q ≤ capacity (cut (i.val+1)) (batch s gs i) := by
  let l := List.range (d+1)
  let f (i : Fin d) (e : Input Q) := ((batch s gs i).map fun g => g.table l e).sum
  apply lower d a b f
  · intro i
    exact cut_factorization List.nodup_range (local_splice (i.val+1))
      (fun _ => (a,b)) (fun _ => (a,b)) (batch s gs i) (h := h)
      (fun g hg => ok g (List.mem_filter.mp hg).1)
  · intro e
    exact (eq e).trans (regroup gs s (fun g => g.table l e))

theorem sum_lower (a b : Q) (gs : List (Group ℕ Q K))
    (ok : ∀ g ∈ gs, AdmissibleGroup (List.range (d+1)) h g.tree)
    (eq : ∀ e, target K (List.range (d+1)) a b e =
      (gs.map fun g => g.table (List.range (d+1)) e).sum)
    (s : Group ℕ Q K → Fin d) :
    Fintype.card Q ≤ (gs.map (fun g => (2 : ℕ) ^ g.tree.crossBits
      (cut ((s g).val+1)))).sum := by
  obtain ⟨i, hi⟩ := batch_lower a b gs ok eq s
  rw [regroup gs s]
  refine le_trans hi (le_trans ?_ (Finset.single_le_sum
    (f := fun j => ((batch s gs j).map (fun g => (2 : ℕ) ^ g.tree.crossBits
      (cut ((s g).val+1)))).sum) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)))
  apply le_of_eq
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  have e : s g = i := of_decide_eq_true (List.mem_filter.mp hg).2
  simp only [e]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Prefix
