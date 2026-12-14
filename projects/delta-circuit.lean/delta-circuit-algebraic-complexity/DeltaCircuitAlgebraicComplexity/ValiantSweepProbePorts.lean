import DeltaCircuitAlgebraicComplexity.ValiantSweepProbeProduct

/-! On chain ports, the labels are actual boundary words. Internal
mismatches can never turn into a legal splice by changing a label. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {Q K : Type} [Field K] {d s : ℕ} {c e : Side} {f h : Ports Q d → K}

theorem stamp_glue (a : Q) (x y z w : Ports Q d)
    (xy : ¬ Off (join e x y)) (zw : ¬ Off (join e z w))
    (eq : stamp a e true y = stamp a e true w) : ¬ Off (join e x w) := by
  have l : (join e x y).1 = (join e x y).2 := not_not.mp xy
  have r : (join e z w).1 = (join e z w).2 := not_not.mp zw
  apply not_not.mpr
  funext i
  have hl := congrFun l i
  have hr := congrFun r i
  have he := congrFun eq i
  cases u : e i.val <;> cases v : e (i.val+1) <;>
    simp [join,stamp,u,v] at hl hr he ⊢ <;> grind

theorem stamp_indicator (K : Type) [Field K] (a : Q) (c e : Side) (b : Bool)
    (t : PathWord Q d) :
    Separated (cutTable c (fun z => @ite K (stamp a e b z = t) (Classical.propDecidable _) 1 0)) 1 := by
  let u := fun x => if stamp a e b (join c x (line t)) = t then (1 : K) else 0
  let v := fun y => if stamp a e b (join c (line t) y) = t then (1 : K) else 0
  have eq : cutTable c (fun z => @ite K (stamp a e b z = t) (Classical.propDecidable _) 1 0) =
      fun x y => u x * v y := by
    funext x y
    by_cases l : stamp a e b (join c x (line t)) = t <;>
      by_cases r : stamp a e b (join c (line t) y) = t <;>
      simp [cutTable,u,v,stamp_split a c e b x y t,l,r]
  rw [eq]
  exact Separated.single _ _

theorem probe_ports (a : Q) (one : Separated (cutTable e f) 1)
    (off : ∀ z, Off z → h z = f z)
    (rows : ∀ y, Readable c s (fun x => h (join e x y)))
    (cols : ∀ x, Readable c s (fun y => h (join e x y))) :
    ∃ g, Readable c (probeBudget s) g ∧ ∀ z, Off z → g z = f z := by
  by_cases hit : ∃ b, Off b ∧ f b ≠ 0
  · obtain ⟨b,bad,nz⟩ := hit
    obtain ⟨u,v,eq⟩ := one_product one
    have same (z : Ports Q d) : join e z z = z := by ext i <;> simp [join]
    have diag (z) : f z = u z * v z := by simpa only [cutTable,same] using eq z z
    rw [diag] at nz
    let R := fun x y : Ports Q d => Off (join e x y)
    have ok (x y) (xy : R x y) : h (join e x y) = u x * v y :=
      (off _ xy).trans (eq x y)
    have bb : R b b := by simpa only [R,same] using bad
    obtain ⟨g,low,hg⟩ := probe_product (H := cutTable e h) (R := R)
      (stamp_match (e := e) a) (stamp_glue a) (stamp_indicator K a c e false)
      (stamp_indicator K a c e true) ok rows cols bb (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)
    exact ⟨g,low,fun z hz => (hg z (by simpa only [R,same] using hz)).trans (diag z).symm⟩
  refine ⟨fun _ => 0,⟨0,Nat.zero_le _,Separated.zero⟩,fun z hz => ?_⟩
  exact (Classical.byContradiction fun ne => hit ⟨z,hz,ne⟩ : f z = 0).symm

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
