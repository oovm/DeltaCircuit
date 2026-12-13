import DeltaCircuitAlgebraicComplexity.ValiantGridEndpointRows

/-! Keep the matched rows modulo every independent one-site transformation
of the opposite rows. The selector is needed only to recover the full target. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K A : Type} [Field K] [Fintype A] {e : Fin d}
  {x : Tensor (Arena d) A K} {f : Fin k → Tensor (Arena d) A K}
  {p q B : ℝ} {read : A → Bool} {F : Arena d → A → A}

def MatchedIndependent (e : Fin d) (read : A → Bool) (f : Fin k → Tensor (Arena d) A K)
    (s b : Bool) : Prop :=
  let h := fun i => keepEnds e read {!s} b (f i)
  let a := fun i => keepEnds e read {s} b (h i)
  let Z := fun i => legMap (tipAt e s) (keepEnds e read {s} (!b) (h i))
  LinearIndependent K ((LinearMap.range (JointResponse.poolMap Z)).mkQ ∘ a)

theorem Essential.matched_independent (ess : Essential B f) (w : ∀ i, Within 1 p (f i))
    (bit : Single 1 (allBit d K) q) (pay : q*p ≤ B)
    (total : (∑ i, f i) = x)
    (sync : ∀ y, x y ≠ 0 → read (y (tipAt e true)) = read (y (tipAt e false)))
    (toggle : ∀ t a, read (F (tipAt e t) a) = !(read a))
    (fix : evaluateAt F x = x) (s b : Bool) :
    MatchedIndependent e read f s b := by
  let h := fun i => keepEnds e read {!s} b (f i)
  let a := fun i => keepEnds e read {s} b (h i)
  let u := fun i => keepEnds e read {s} (!b) (h i)
  let Z := fun i => legMap (tipAt e s) (u i)
  obtain ⟨matched,other⟩ := synced_rows sync s b
  have hs : ∑ i, h i = keepEnds e read {!s} b x := by
    unfold h
    rw [← map_sum,total]
  have hu : ∑ i, u i = 0 := by
    unfold u
    rw [← map_sum,hs,other]
  apply ess.independent_mod_changes a Z (mirrorAdd F)
  · unfold a
    rw [← map_sum,hs,matched,total]
    exact mirror_fix sync toggle fix _ (Finset.singleton_nonempty _) _
  · intro M
    unfold Z
    rw [← legMap_sum,hu]
    funext y
    classical
    simp [legMap,varyMap,action]
  · intro i t M
    apply (w i).mirror_local bit pay
    exact (keepEnds_local e read {!s} b _).comp (combine_endpoint_rows e read s b (h i) t M)

theorem power_mismatch (K : Type) [Field K] (n k : ℕ) (e : Fin d)
    (bit : Single 1 (allBit d K) q) (pay : q*p ≤ B) :
    let z := copies (fullBlock d K) (n+1)
    let := z.finite
    ∃ project : z.alphabet → Bool,
      ∀ g : Fin k → Tensor (Arena d) z.alphabet K, (∑ i, g i) = z.data →
      Essential B g → (∀ i, Within 1 p (g i)) →
      ∀ s b, MatchedIndependent e project g s b := by
  let z := copies (fullBlock d K) (n+1)
  let := z.finite
  obtain ⟨proj,flip,sync,toggle,_,fix⟩ := power_switch K e n
  exact ⟨proj,fun _ total ess w => ess.matched_independent w bit pay total sync toggle fix⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
