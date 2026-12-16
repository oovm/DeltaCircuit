import DeltaCircuitAlgebraicComplexity.ValiantWireFacingInterpolate

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}


/-- Weighting the first end of a wire is a row or a column scaling
according to its native side. No common cut is assumed. -/
theorem tilt_rank (c : Ends E Bool) (J : Finset E) (t : E → Fin w → K)
    (F : Table E K w) : cutRank c (tilt J t F) ≤ cutRank c F := by
  let A := Matrix.of fun x y => F (splice c x y)
  let l := fun x : Input E w => ∏ e ∈ J, if c.1 e then (1 : K) else t e (x.1 e)
  let r := fun y : Input E w => ∏ e ∈ J, if c.1 e then t e (y.1 e) else (1 : K)
  have eq : Matrix.of (fun x y => tilt J t F (splice c x y)) =
      diagonal l * A * diagonal r := by
    ext x y
    have split : (∏ e ∈ J, t e ((splice c x y).1 e)) = l x * r y := by
      unfold l r
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro e _
      cases he : c.1 e <;> simp [splice,he]
    simp only [Matrix.of_apply,tilt,split,Matrix.mul_diagonal,Matrix.diagonal_mul,A]
    ring
  unfold cutRank
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem tilt_blind {r : ℕ} {F : Table E K w} (pass : Passes r F)
    (J : Finset E) (small : J.card ≤ r) (t : E → Fin w → K)
    (H : Table E K w) (test : OpenOn ∅ H) :
    pairing H (tilt J t F) = pairing H (tilt J t (agree K)) := by
  let G : Table E K w := fun z => H z * ∏ e ∈ J, t e (z.1 e)
  have op : OpenOn J G := by
    intro s hs z
    unfold G
    rw [test s (by simp) z]
    congr 1
    exact prod_congr rfl fun e he => by simp [orient,hs e he]
  simpa only [pairing,G,tilt,mul_assoc] using pass J small G op

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
