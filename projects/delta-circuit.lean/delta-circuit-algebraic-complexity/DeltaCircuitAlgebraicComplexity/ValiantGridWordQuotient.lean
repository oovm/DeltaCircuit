import DeltaCircuitAlgebraicComplexity.ValiantGridWordRecovery

/-! Charge every local translation to a selector slot. A single endpoint
matrix acts on every nonmatching word, regardless of the number of words. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k n r : ℕ} {K A J : Type} [Field K] [Fintype A] [Fintype J]
  {e : Fin d} {z w : Format (Arena d) K}
  {x : Tensor (Arena d) A K} {f : Fin k → Tensor (Arena d) A K}
  {p q B : ℝ}

theorem Within.orbit_local {g : Tensor (Arena d) A K} (h : Within 1 p x)
    (bit : Single 1 (allBit d K) q) (pay : q^r*p ≤ B) (F : J → Arena d → A → A)
    (card : Fintype.card J ≤ 2^r)
    (loc : Locally (box x) (box g)) : Within 1 B (orbitSum F g) := by
  obtain ⟨u,t,buy,le,m⟩ := h
  have stock : Single 1 u t := ⟨_,buy,.id _⟩
  let v := fun j => evaluateAt (F j) g
  let hJ := (Fintype.equivFin J).symm
  have eq : orbitSum F g = ∑ i, (v ∘ hJ) i := (Equiv.sum_comp hJ v).symm
  rw [eq]
  obtain ⟨l,b,im⟩ := stock.select_indices bit card (v ∘ hJ)
    (fun j => (m.comp loc).comp (evaluate_local (F (hJ j)) g))
  exact ⟨l,_,b,(mul_le_mul_of_nonneg_left le (pow_pos bit.pos r).le).trans pay,im⟩

theorem Essential.word_independent [DecidableEq J]
    (ess : Essential B f) (w : ∀ i, Within 1 p (f i))
    (bit : Single 1 (allBit d K) q) (pay : q^r*p ≤ B)
    (total : (∑ i, f i) = x) (read : A → J) (F : J → Arena d → A → A)
    (orb : WordOrbit e (box x) J read F) (card : Fintype.card J ≤ 2^r)
    (s : Bool) (b : J) :
    MatchedIndependent e (fun a => decide (read a = b)) f s true := by
  let hit := fun a => decide (read a = b)
  let h := fun i => keepEnds e hit {!s} true (f i)
  let a := fun i => keepEnds e hit {s} true (h i)
  let u := fun i => keepEnds e hit {s} false (h i)
  let Z := fun i => legMap (tipAt e s) (u i)
  have sync (y : Arena d → A) (ne : x y ≠ 0) :
      hit (y (tipAt e true)) = hit (y (tipAt e false)) :=
    congrArg (fun v => decide (v = b)) (orb.sync y ne)
  obtain ⟨matched,other⟩ := synced_rows sync s true
  have hs : ∑ i, h i = keepEnds e hit {!s} true x := by
    unfold h
    rw [← map_sum,total]
  have hu : ∑ i, u i = 0 := by
    unfold u
    rw [← map_sum,hs]
    exact other
  apply ess.independent_mod_changes a Z (orbitSum F)
  · unfold a
    rw [← map_sum,hs,matched,total]
    exact orb.recover s b
  · intro M
    unfold Z
    rw [← legMap_sum,hu]
    funext y
    simp [legMap_apply]
  · intro i t M
    apply (w i).orbit_local bit pay F card
    exact (keepEnds_local e hit {!s} true _).comp
      (combine_endpoint_rows e hit s true (h i) t M)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
