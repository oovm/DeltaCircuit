import DeltaCircuitAlgebraicComplexity.ValiantSweepSeparateProbes

/-! Preserve the original set of prescribed inputs through any
sequence of coordinate freezes. Both probes use the original labels. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {Q K : Type} [Field K] {d s : ℕ} {c e : Side}
  {φ : Ports Q d → Ports Q d} {f : Ports Q d → K}

def KeepsJoins (φ : Ports Q d → Ports Q d) :=
  ∀ v x y, φ (join v x y) = join v (φ x) (φ y)

def FillsAt (c : Side) (s : ℕ) (φ : Ports Q d → Ports Q d) (f : Ports Q d → K) :=
  ∃ g, Readable c s g ∧ ∀ z, Off (φ z) → g z = f (φ z)

theorem keep_freeze (keep : KeepsJoins φ) (e : Side) (b : Ports Q d) :
    KeepsJoins (fun x => φ (join e x b)) ∧ KeepsJoins (fun y => φ (join e b y)) := by
  have same (v : Side) : join v b b = b := by ext i <;> simp [join]
  constructor <;> intro v x y <;> dsimp only
  · rw [← keep,← commute_mix v e,same]
  · rw [← keep,← commute_mix v e,same]

theorem stamp_after (K : Type) [Field K] (a : Q) (keep : KeepsJoins φ)
    (c e : Side) (b : Bool) (t : PathWord Q d) :
    Separated (cutTable c (fun z => @ite K (stamp a e b (φ z) = t)
      (Classical.propDecidable _) 1 0)) 1 := by
  have h := pull_table (stamp_indicator K a c e b t) φ φ
  convert h using 1
  funext x y
  by_cases eq : stamp a e b (join c (φ x) (φ y)) = t <;> simp [cutTable,keep c,eq]

theorem fill_from_branches {q : ℕ} (a : Q) (keep : KeepsJoins φ) (one : Separated (cutTable e f) 1)
    (rows : ∀ y, FillsAt c s (fun x => φ (join e x y)) f)
    (cols : ∀ x, FillsAt c q (fun y => φ (join e x y)) f) :
    FillsAt c (branchBudget s q) φ f := by
  by_cases hit : ∃ b, Off (φ b) ∧ f (φ b) ≠ 0
  · obtain ⟨b,bad,nz⟩ := hit
    obtain ⟨u,v,eq⟩ := one_product one
    have same (z : Ports Q d) : join e z z = z := by ext i <;> simp [join]
    have diag (z) : f z = u z * v z := by simpa only [cutTable,same] using eq z z
    rw [diag] at nz
    choose H hr ho using rows
    choose M mr mo using cols
    dsimp only at ho mo
    let R := fun x y => Off (join e (φ x) (φ y))
    have hv (x y) (xy : R x y) : H y x = u (φ x) * v (φ y) := by
      rw [ho y x (by rw [keep]; exact xy),keep]
      exact eq _ _
    have mv (x y) (xy : R x y) : M x y = u (φ x) * v (φ y) := by
      rw [mo x y (by rw [keep]; exact xy),keep]
      exact eq _ _
    have bb : R b b := by simpa only [R,same] using bad
    obtain ⟨g,low,hg⟩ := separate_probes (H := flip H) (M := M) (R := R)
      (U := u ∘ φ) (V := v ∘ φ) (P := stamp a e false ∘ φ) (D := stamp a e true ∘ φ)
      (fun x y => stamp_match a (φ x) (φ y))
      (fun x y z w => stamp_glue a (φ x) (φ y) (φ z) (φ w))
      (stamp_after K a keep c e false) (stamp_after K a keep c e true)
      hv mv hr mr bb (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)
    exact ⟨g,low,fun z hz => (hg z (by simpa only [R,same] using hz)).trans (diag _).symm⟩
  refine ⟨fun _ => 0,⟨0,Nat.zero_le _,Separated.zero⟩,fun z hz => ?_⟩
  exact (Classical.byContradiction fun ne => hit ⟨z,hz,ne⟩ : f (φ z) = 0).symm

theorem fill_from_freezes (a : Q) (keep : KeepsJoins φ) (one : Separated (cutTable e f) 1)
    (rows : ∀ y, FillsAt c s (fun x => φ (join e x y)) f)
    (cols : ∀ x, FillsAt c s (fun y => φ (join e x y)) f) :
    FillsAt c (probeBudget s) φ f := by
  exact fill_from_branches a keep one rows cols

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
