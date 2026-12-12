import DeltaCircuitAlgebraicComplexity.ValiantPrefixLower

/-! The prefix budget is sharp: one batch with a full state index
can carry the entire table, even if all other batches are empty. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Prefix

variable {K Q : Type} [Field K] [Fintype Q]

private theorem split_state (K : Type) [Field K] (a : Q) (k m : ℕ) (le : k ≤ m) :
    ∃ (u : Q → Q → Input Q → K) (v : Q → Input Q → K), ∀ b x y,
      target K (List.range m) a b (splice k x y) = ∑ r, u r b x * v r y := by
  classical
  induction k generalizing m with
  | zero =>
    refine ⟨fun r b _ => if r = b then 1 else 0,
      fun r y => target K (List.range m) a r y, ?_⟩
    intro b x y
    have eq : splice 0 x y = y := by funext i; simp [splice]
    simp [eq]
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨u, v, eq⟩ := ih m (Nat.le_of_succ_le_succ le)
      let tail (x : Input Q) (i : ℕ) := x (i+1)
      refine ⟨fun r b x => if (x 0).2 = b then u r (x 0).1 (tail x) else 0,
        fun r y => v r (tail y), ?_⟩
      intro b x y
      have rest : (fun i => splice (k+1) x y i.succ) = splice k (tail x) (tail y) := by
        funext i
        simp [splice, tail]
      have head : splice (k+1) x y 0 = x 0 := by simp [splice]
      rw [List.range_succ_eq_map]
      by_cases e : (x 0).2 = b
      · simpa only [target, wires, shift_wires, head, rest, e, true_and, ↓reduceIte]
          using eq (x 0).1 (tail x) (tail y)
      · simp [target, wires, head, e]

theorem full_rank_budget (K : Type) [Field K] (a b : Q) {k m : ℕ} (le : k ≤ m) :
    PreRank k (target K (List.range m) a b) (Fintype.card Q) := by
  obtain ⟨u, v, eq⟩ := split_state K a k m le
  exact ⟨Q, inferInstance, fun r => u r b, v, rfl, eq b⟩

def Feasible (K : Type) [Field K] (a b : Q) {d : ℕ} (budget : Fin d → ℕ) : Prop :=
  ∃ (f : Fin d → Input Q → K) (n : Fin d → ℕ), (∀ i, n i ≤ budget i) ∧
    (∀ i, PreRank (i.val+1) (f i) (n i)) ∧
    ∀ e, target K (List.range (d+1)) a b e = ∑ i, f i e

theorem feasible_iff (K : Type) [Field K] (a b : Q) {d : ℕ} (budget : Fin d → ℕ) :
    Feasible K a b budget ↔ ∃ i, Fintype.card Q ≤ budget i := by
  constructor
  · rintro ⟨f, n, le, cost, eq⟩
    obtain ⟨i, hi⟩ := lower d a b f n cost eq
    exact ⟨i, hi.trans (le i)⟩
  · rintro ⟨i, hi⟩
    refine ⟨fun j => if j = i then target K (List.range (d+1)) a b else fun _ => 0,
      fun j => if j = i then Fintype.card Q else 0, ?_, ?_, ?_⟩
    · intro j
      by_cases e : j = i <;> simp [e, hi]
    · intro j
      by_cases e : j = i
      · subst j
        simp only [↓reduceIte]
        exact full_rank_budget K a b (by omega)
      · simp only [e, ↓reduceIte]
        exact Separated.zero
    · intro e
      simp [ite_apply]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Prefix
