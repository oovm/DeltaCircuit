import DeltaCircuitAlgebraicComplexity.ValiantWireFacingError

/-! One flat simultaneously eliminates the unbalanced *individual*
terms in all orientations. The dimension loss is charged before any
cancellation; all matrices act on the same word space. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}

open Module

theorem shared_kernel {X D : Type} [Fintype X] [DecidableEq X]
    (A : D → Matrix X X K) (T : Finset D) :
    ∃ W : Submodule K (X → K), Fintype.card X ≤ finrank K W + ∑ t ∈ T, (A t).rank ∧
      ∀ t ∈ T, ∀ x ∈ W, A t *ᵥ x = 0 := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨⊤,by simp [finrank_pi],by simp⟩
  | @insert t T ht ih =>
    obtain ⟨U,bound,zero⟩ := ih
    let L := LinearMap.ker (A t).mulVecLin
    refine ⟨U ⊓ L,?_,?_⟩
    · have dim := Submodule.finrank_sup_add_finrank_inf_eq U L
      have cap : finrank K (U ⊔ L : Submodule K (X → K)) ≤ Fintype.card X := by
        simpa only [finrank_pi] using (U ⊔ L : Submodule K (X → K)).finrank_le
      have loss : (A t).rank + finrank K L = Fintype.card X := by
        rw [Matrix.rank]
        simpa only [L,finrank_pi] using (A t).mulVecLin.finrank_range_add_finrank_ker
      rw [sum_insert ht]
      omega
    · intro j hj x hx
      rcases mem_insert.mp hj with rfl|mem
      · exact LinearMap.mem_ker.mp hx.2
      · exact zero j mem x hx.1

def masks (o : Input E w) (a : I → Ends E Bool) (u v : I → Table E K w)
    (p : ℕ) (t : (E → Bool) × I) : Square E K w :=
  if skew t.1 p (a t.2) then raw t.1 o a u v t.2 else 0

theorem masked_rank (pos : 0 < w) (p : ℕ) (t : (E → Bool) × I) :
    (masks o a u v p t).rank ≤ w^(Fintype.card E - p) := by
  unfold masks
  split
  · rename_i hit
    obtain ⟨rev,save⟩ := hit
    refine (oriented_term t.1 (a t.2) rev (u t.2) (v t.2) (o := o)).trans ?_
    apply Nat.pow_le_pow_right pos
    have eq := sign_sum univ (orient t.1 (a t.2)) rev
    rw [card_univ] at eq
    omega
  · simp

def Silent (W : Submodule K (Word E w → K)) (o : Input E w) (a : I → Ends E Bool)
    (u v : I → Table E K w) (p : ℕ) : Prop :=
  ∀ s i, skew s p (a i) → ∀ x ∈ W, raw s o a u v i *ᵥ x = 0

theorem common_silence (pos : 0 < w) (p : ℕ) (o : Input E w) (a : I → Ends E Bool)
    (u v : I → Table E K w) :
    ∃ W : Submodule K (Word E w → K), Silent W o a u v p ∧
      w ^ Fintype.card E ≤ finrank K W +
        (2 ^ Fintype.card E * Fintype.card I) * w ^ (Fintype.card E - p) := by
  obtain ⟨W,dim,kill⟩ := shared_kernel (masks o a u v p) univ
  refine ⟨W,?_,?_⟩
  · intro s i hit x hx
    have eq := kill (s,i) (mem_univ _) x hx
    simpa only [masks,hit,↓reduceIte] using eq
  · have le := sum_le_sum (s := univ) fun t _ => masked_rank (o := o) (a := a)
      (u := u) (v := v) pos p t
    have ans := dim.trans (Nat.add_le_add_left le _)
    simpa only [Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,
      sum_const,card_univ,smul_eq_mul] using ans

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
