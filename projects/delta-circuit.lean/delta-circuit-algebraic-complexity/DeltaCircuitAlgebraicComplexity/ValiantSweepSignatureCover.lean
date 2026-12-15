import DeltaCircuitAlgebraicComplexity.ValiantSweepSignatureTree

/-! Restrict to the d+1 positions read by a chain. A family of
selected switches can be compressed before charging any tree cost. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live ChoiceTree
open scoped Classical

variable {Q K : Type} [Field K] {d n : ℕ} {c u v : Side} {f : Ports Q d → K}
  {P : Side → Prop}

theorem unfillable_prefix (same : ∀ i, i ≤ d → u i = v i)
    (hard : Unfillable f u n) : Unfillable f v n := by
  have eq (x y : Ports Q d) : join u x y = join v x y := by
    apply Prod.ext <;> funext i
    · simp only [join,same i.val i.isLt.le]
    · simp only [join,same (i.val+1) i.isLt]
  intro g ok r rep
  apply hard g ok r
  simp only [eq]
  exact rep

theorem code_nonempty (P : Side → Prop) (d : ℕ) : (codeSet P d).Nonempty :=
  ⟨_,mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩⟩

theorem signature_cover (P : Side → Prop) (c : Side) (d : ℕ) :
    ∃ T : ChoiceTree, T.leaves = (codeSet P d).card ∧ accepts P T ∧
      ∀ (f : Ports Q d → K) (n : ℕ), (∀ v, directions c T v → Unfillable f v n) →
        ∀ b : CutCode P → Bool, Unfillable f (turnCut c (b ∘ cutCode P)) n := by
  obtain ⟨T,size,ok,all⟩ := signature_tree c (code_nonempty P d)
  refine ⟨T,size,ok,fun g m high b => ?_⟩
  obtain ⟨w,hw,eq⟩ := all b
  apply unfillable_prefix _ (high w hw)
  intro i hi
  exact eq i (mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)

theorem signature_bound (S : Finset Side) (d : ℕ) :
    (codeSet (fun e => e ∈ S) d).card ≤ 2^S.card := by
  let code := fun e => e ∈ S
  have le : (codeSet code d).card ≤ Fintype.card (↥S → Bool) := card_le_univ _
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] using le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
