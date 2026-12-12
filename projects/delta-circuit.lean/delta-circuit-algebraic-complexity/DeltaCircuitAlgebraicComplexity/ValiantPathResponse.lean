import DeltaCircuitAlgebraicComplexity.ValiantReplay

/-! A single path family whose every nonzero translation difference is
complete for the same branching model. No bound depends on the direction. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial

variable {K σ τ : Type} [Field K]

theorem branch_degree {p : MvPolynomial σ K} {s : ℕ} (h : Computes .branch p s) :
    p.totalDegree ≤ s+1 := by
  obtain ⟨S, n, prog, out, le⟩ := h
  have atom {a : MvPolynomial σ K} (h : Atom a) : a.totalDegree ≤ 1 := by
    rcases h with ⟨c,rfl⟩ | ⟨i,rfl⟩ <;> simp
  suffices ∀ q ∈ S, q.totalDegree ≤ n+1 from (this _ out).trans (by omega)
  clear out le
  induction prog with
  | initial => exact fun _ ha => atom ha
  | extend _ e ih =>
    cases e with
    | add a b =>
      intro q hq
      rcases Set.mem_insert_iff.mp hq with rfl | h
      · exact (totalDegree_add _ _).trans ((max_le (ih _ a) (ih _ b)).trans (by omega))
      · exact (ih _ h).trans (by omega)
    | sub a b =>
      intro q hq
      rcases Set.mem_insert_iff.mp hq with rfl | h
      · exact (totalDegree_sub _ _).trans ((max_le (ih _ a) (ih _ b)).trans (by omega))
      · exact (ih _ h).trans (by omega)
    | mul a _ ok =>
      intro q hq
      rcases Set.mem_insert_iff.mp hq with rfl | h
      · exact (totalDegree_mul _ _).trans
          (Nat.add_le_add (ih _ a) (atom (ok.resolve_left (by intro eq; cases eq))))
      · exact (ih _ h).trans (by omega)

private theorem dot_replay {f : Pair σ → MvPolynomial τ K} (hf : Cheap f) (A : Finset σ) :
    Replay (∑ i ∈ A, f (.inl i) * f (.inr i)) (1 + A.card*7) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.card_empty]
    exact Replay.tree (.leaf (.inl ⟨0, by simp⟩)) (by decide)
  | @insert i A hi ih =>
    have a (j) : Replay (f j) 3 := by
      obtain ⟨_, tree, le⟩ := hf j
      exact Replay.tree tree (by omega)
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      show 1+(A.card+1)*7 = 3+3+(1+A.card*7)+1 by omega]
    intro S b run x hx
    exact Replay.add (Replay.mul (a (.inl i)) (a (.inr i))) ih run hx

variable [Fintype σ] {p : MvPolynomial σ K} {s : ℕ}

private theorem probe_replay (h : Computes .branch p s)
    {f : Pair σ → MvPolynomial τ K} (hf : Cheap f) :
    Replay (bind₁ f (probe p)) (7*s+3+(1+Fintype.card σ*7)+1) := by
  simp only [probe, map_add, bind₁_rename, map_sum, map_mul, bind₁_X_right]
  exact Replay.add (replay_bind h (fun i => hf (.inl i))) (dot_replay hf Finset.univ)

private theorem lift_replay (h : Computes .branch p s)
    {f : Pair (Pair σ) → MvPolynomial τ K} (hf : Cheap f) :
    Replay (bind₁ f (double (probe p))) (2*(7*s+3+(1+Fintype.card σ*7)+1)) := by
  rw [double, map_mul, bind₁_rename, bind₁_rename, two_mul]
  exact Replay.mul (probe_replay h (fun i => hf (.inl i))) (probe_replay h (fun i => hf (.inr i)))

theorem response_branch (h : Computes .branch p s) (v : Pair (Pair σ) → K) :
    Computes .branch (response (double (probe p)) v) (28*s + 28*Fintype.card σ + 21) := by
  have tr : Cheap (fun i => (X i + C (v i) : MvPolynomial (Pair (Pair σ)) K)) :=
    fun i => ⟨_, .add (.leaf (.inr ⟨i,rfl⟩)) (.leaf (.inl ⟨v i,rfl⟩)), le_rfl⟩
  have orig : Replay (bind₁ X (double (probe p))) (2*(7*s+3+(1+Fintype.card σ*7)+1)) :=
    lift_replay h (f := (X : Pair (Pair σ) → MvPolynomial (Pair (Pair σ)) K))
      (fun i => ⟨_, .leaf (.inr ⟨i,rfl⟩), by decide⟩)
  rw [bind₁_X_left, AlgHom.id_apply] at orig
  exact (Replay.computes (Replay.sub (lift_replay h tr) orig)).weaken (by omega)

namespace Path

abbrev Directions (K : Type) := ∀ n, Pair (Pair (Vars n)) → K

theorem at_zero (K : Type) [Field K] (n : ℕ) :
    eval (0 : Vars n → K) (universal K n) = 0 := by
  simp [universal, states, advance, term]

theorem response_budget (v : Directions K) (n : ℕ) :
    Computes .branch ((liftedResponse (family K) v).poly n) (329 * (n+1)^3) := by
  obtain ⟨_, run, out⟩ := run_states (I := Fin (n+1)) (K := K) (n+1) X
      (fun i => .inr ⟨i, rfl⟩)
  have h : Computes .branch (universal K n) (7 * (n+1)^3) := by
    refine ⟨_, _, run, out 0, ?_⟩
    simp only [Fintype.card_fin, pow_succ, pow_zero, Nat.one_mul]
    exact le_of_eq (by ac_rfl)
  apply (response_branch h (v n)).weaken
  have card : Fintype.card (Vars n) = 4 * (n+1)^3 := by
    simp only [Vars, Labels, Edge, Fintype.card_prod, Fintype.card_fin, pow_succ, pow_zero, Nat.one_mul]
    ac_rfl
  rw [card]
  have : 0 < (n+1)^3 := Nat.pow_pos (Nat.succ_pos _)
  omega

theorem response_in_vbp (v : Directions K) : liftedResponse (family K) v ∈ VBP K := by
  refine ⟨⟨⟨16,3, fun n => ?_⟩, ⟨330,3, fun n => ?_⟩⟩, 329,3, response_budget v⟩
  · change Fintype.card (Pair (Pair (Vars n))) ≤ _
    have card : Fintype.card (Vars n) = 4 * (n+1)^3 := by
      simp only [Vars, Labels, Edge, Fintype.card_prod, Fintype.card_fin, pow_succ, pow_zero, Nat.one_mul]
      ac_rfl
    simp only [Pair, Fintype.card_sum, card]
    omega
  · have pos : 0 < (n+1)^3 := Nat.pow_pos (Nat.succ_pos _)
    exact (branch_degree (response_budget v n)).trans (by omega)

/-- The same underlying polynomial works for every sequence of directions,
even when the sequence has no uniform description. -/
theorem separation_iff_response (v : Directions K) (hv : ∀ n, v n ≠ 0) :
    VF K ⊂ VBP K ↔ liftedResponse (family K) v ∉ VF K := by
  constructor
  · intro sep h
    exact (separation_iff K).mp sep
      (vf_of_every_response (p := family K) (v := v) (family_in_vbp K).1 (at_zero K) hv h)
  · intro lower
    exact ⟨vf_subset_vbp, fun back => lower (back (response_in_vbp v))⟩

end Path
end DeltaCircuit.AlgebraicComplexity.Valiant
