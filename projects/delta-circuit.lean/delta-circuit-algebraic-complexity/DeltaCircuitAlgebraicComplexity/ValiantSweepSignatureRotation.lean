import DeltaCircuitAlgebraicComplexity.ValiantSweepSignatureRefine

/-! Test only the groups that are already hard in the base direction.
If each can escape separately, any simultaneous refinement must be too large. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live ChoiceTree
open scoped Classical

variable {J Q K : Type} [Field K] {d n L b : ℕ} {c : Side} {P : Side → Prop}
  {f : J → Ports Q d → K} {S : Finset J}

def Rotation (f : J → Ports Q d → K) (S : Finset J) (P : Side → Prop)
    (c : Side) (L n : ℕ) : Prop :=
  ∀ T : ChoiceTree, T.leaves ≤ L → accepts P T →
    ∃ k ∈ S, ∀ v, directions c T v → Unfillable (f k) v n

def Stays (F : Ports Q d → K) (P : Side → Prop) (c : Side) (b n : ℕ) :=
  ∀ T : ChoiceTree, T.leaves ≤ b → accepts P T →
    ∀ v, directions c T v → Unfillable F v n

theorem escape_product (rotate : Rotation f S P c L n) (t : J → ChoiceTree)
    (ok : ∀ i ∈ S, accepts P (t i))
    (escape : ∀ i ∈ S, ∃ v, directions c (t i) v ∧ ¬ Unfillable (f i) v n) :
    L < ∏ i ∈ S, (t i).leaves := by
  obtain ⟨u,size,good,all⟩ := joint_tree S t ok
  apply lt_of_not_ge
  intro small
  obtain ⟨i,hi,high⟩ := rotate u (size.trans_le small) good
  obtain ⟨v,hv,low⟩ := escape i hi
  exact low (high v (all i hi c v hv))

theorem fixed_or_many (rotate : Rotation f S P c L n) (b : ℕ) :
    (∃ k ∈ S, Stays (f k) P c b n) ∨ L < b^S.card := by
  by_cases fixed : ∃ k ∈ S, Stays (f k) P c b n
  · exact .inl fixed
  have pick (k) (hk : k ∈ S) :
      ∃ T : ChoiceTree, T.leaves ≤ b ∧ accepts P T ∧
        ∃ v, directions c T v ∧ ¬ Unfillable (f k) v n := by
    have miss : ¬ Stays (f k) P c b n := fun ok => fixed ⟨k,hk,ok⟩
    unfold Stays at miss
    push Not at miss
    exact miss
  let _ : Nonempty ChoiceTree := ⟨leaf⟩
  choose! t size ok escape using pick
  apply Or.inr
  apply (escape_product rotate t ok escape).trans_le
  simpa only [prod_const] using prod_le_prod size

theorem selected_signature (rotate : Rotation f S P c L n) {A : Side → Prop}
    (sub : ∀ e, A e → P e) (small : (codeSet A d).card ≤ L) :
    ∃ k ∈ S, ∀ u : CutCode A → Bool, Unfillable (f k) (turnCut c (u ∘ cutCode A)) n := by
  obtain ⟨T,size,ok,all⟩ := signature_cover (Q := Q) (K := K) A c d
  obtain ⟨k,hk,high⟩ := rotate T (size.trans_le small) (accepts_mono ok sub)
  exact ⟨k,hk,all _ _ high⟩

theorem fixed_all_trees (rotate : Rotation f S P c L n)
    (small : (codeSet P d).card ≤ L) :
    ∃ k ∈ S, ∀ T : ChoiceTree, accepts P T →
      ∀ v, directions c T v → Unfillable (f k) v n := by
  obtain ⟨k,hk,all⟩ := selected_signature rotate (fun e he => he) small
  refine ⟨k,hk,fun T ok v hv => ?_⟩
  obtain ⟨u,eq⟩ := tree_function ok hv
  have same : v = turnCut c (u ∘ cutCode P) := funext eq
  rw [same]
  exact all u

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
