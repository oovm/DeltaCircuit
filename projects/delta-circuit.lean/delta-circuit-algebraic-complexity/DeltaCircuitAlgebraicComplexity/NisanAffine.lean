import DeltaCircuitAlgebraicComplexity.NisanHomogeneous

namespace DeltaCircuit.AlgebraicComplexity.Nisan

variable {σ K : Type} [Field K] [DecidableEq σ]

/-- One nonzero term of an affine edge label, expanded as a parallel
edge. A missing letter denotes a constant transition. The tail is a
previously computed suffix polynomial, not a newly supplied oracle. -/
structure Term (σ K : Type) where
  weight : K
  symbol : Option σ
  tail : Series σ K

def Term.value (t : Term σ K) : Series σ K :=
  t.weight • (match t.symbol with
    | none => t.tail
    | some x => product (letter x) t.tail)

def outgoing : List (Term σ K) → Series σ K
  | [] => scalar 0
  | t :: ts => t.value + outgoing ts

/-- A vertex is added in reverse topological order. Its budget charges
one vertex plus the expanded label size, including repeated edges. -/
inductive AffineStep : Pool σ K → Nat → Pool σ K → Prop where
  | vertex {S : Pool σ K} (ts : List (Term σ K)) (old : ∀ t ∈ ts, t.tail ∈ S) :
      AffineStep S (ts.length + 1) (insert (outgoing ts) S)

def HasABP (P : Series σ K) (s : Nat) : Prop :=
  Budget.Achievable AffineStep (constants σ K) (fun S => P ∈ S) s

variable {S : Pool σ K} {k : Nat}

theorem branch_constants (run : Budget.Run BranchStep (constants σ K) S k) :
    constants σ K ⊆ S := by
  induction run with
  | initial => exact Set.Subset.rfl
  | extend _ step ih =>
    cases step <;> exact fun _ h => Or.inr (ih h)

theorem compile_edges (ts : List (Term σ K))
    (run : Budget.Run BranchStep (constants σ K) S k)
    (old : ∀ t ∈ ts, t.tail ∈ S) :
    ∃ T m, Budget.Run BranchStep (constants σ K) T m ∧ S ⊆ T ∧
      outgoing ts ∈ T ∧ m ≤ k + 3 * ts.length := by
  induction ts with
  | nil => exact ⟨S, k, run, Set.Subset.rfl, branch_constants run ⟨0, rfl⟩, by simp⟩
  | cons t ts ih =>
    obtain ⟨T, m, earlier, sub, rest, cost⟩ :=
      ih (fun u hu => old u (List.mem_cons_of_mem _ hu))
    have tail := sub (old t (List.mem_cons_self ..))
    have term : ∃ U j, Budget.Run BranchStep (constants σ K) U j ∧ T ⊆ U ∧
        t.value ∈ U ∧ j ≤ m+2 := by
      obtain ⟨a, sym, P⟩ := t
      cases sym with
      | none =>
        exact ⟨_, _, earlier.extend (.scale tail a), Set.subset_insert ..,
          Set.mem_insert .., by omega⟩
      | some x =>
        have r := earlier.extend (.prepend tail x)
        exact ⟨_, _, r.extend (.scale (Set.mem_insert ..) a),
          fun _ h => Or.inr (Or.inr h), Set.mem_insert .., le_rfl⟩
    obtain ⟨U, j, done, more, val, count⟩ := term
    exact ⟨_, _, done.extend (.add val (more rest)), fun _ h => Or.inr (more (sub h)),
      Set.mem_insert .., by rw [List.length_cons]; omega⟩

theorem compile_affine (run : Budget.Run AffineStep (constants σ K) S k) :
    ∃ T m, Budget.Run BranchStep (constants σ K) T m ∧ S ⊆ T ∧ m ≤ 3*k := by
  induction run with
  | initial => exact ⟨_, _, .initial, Set.Subset.rfl, le_rfl⟩
  | extend _ step ih =>
    obtain ⟨T, m, prev, sub, budget⟩ := ih
    cases step with
    | vertex ts old =>
      obtain ⟨U, j, run, more, out, cost⟩ :=
        compile_edges ts prev (fun t ht => sub (old t ht))
      refine ⟨U, j, run, ?_, by omega⟩
      rintro P (rfl | h)
      · exact out
      · exact more (sub h)

theorem HasABP.toBranch {P : Series σ K} (h : HasABP P k) : HasBranch P (3*k) := by
  obtain ⟨S, m, run, out, cost⟩ := h
  obtain ⟨T, j, compiled, sub, bound⟩ := compile_affine run
  exact ⟨T, j, compiled, sub out, bound.trans (Nat.mul_le_mul_left _ cost)⟩

theorem pal_abp_lower (e : Bool → σ) (inj : Function.Injective e) (n : Nat)
    (h : HasABP (pal e n : Series σ K) k) : 2 ^ n ≤ 3*k + 1 :=
  pal_branch_lower e inj n h.toBranch

end DeltaCircuit.AlgebraicComplexity.Nisan
