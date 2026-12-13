import DeltaCircuitAlgebraicComplexity.ValiantGridMirrorFilter

/-! A linear relation can be used to cancel one summand by rescaling
the others. This remains impossible after any reconstructible endpoint mask. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K A : Type} [Field K] [Fintype A] {e : Fin d}
  {x : Tensor (Arena d) A K} {f : Fin k → Tensor (Arena d) A K}
  {p q B : ℝ} {read : A → Bool} {F : Arena d → A → A}

theorem Essential.independent (ess : Essential B f) (w : ∀ i, Within 1 p (f i)) (le : p ≤ B) :
    LinearIndependent K f := by
  apply Fintype.linearIndependent_iff.mpr
  intro c rel j
  by_contra nz
  let g (a : Fin k) := (1 - (c j)⁻¹ * c a) • f a
  have sum : (∑ a, g a) = ∑ a, f a := by
    simp only [g,sub_smul,one_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,
      rel,smul_zero,sub_zero]
  have gone : g j = 0 := by simp [g,nz]
  have cap (a : Fin k) : Within 1 p (g a) := by
    obtain ⟨s,t,buy,h,loc⟩ := w a
    exact ⟨s,t,buy,h,loc.scale _⟩
  have fewer := within_sum cap le (Finset.univ.erase j)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ j),gone,sub_zero,sum] at fewer
  exact ess Finset.univ _ (Finset.card_erase_lt_of_mem (Finset.mem_univ j)) fewer

theorem Essential.mask_independent (ess : Essential B f) (w : ∀ i, Within 1 p (f i))
    (bit : Single 1 (allBit d K) q) (pay : q*p ≤ B)
    (total : (∑ a, f a) = x)
    (sync : ∀ y, x y ≠ 0 → read (y (tipAt e true)) = read (y (tipAt e false)))
    (toggle : ∀ s a, read (F (tipAt e s) a) = !(read a))
    (fix : evaluateAt F x = x) (E : Finset Bool) (hne : E.Nonempty) (b : Bool) :
    LinearIndependent K (fun a => keepEnds e read E b (f a)) := by
  let M := keepEnds (K := K) e read E b
  let T := (mirrorAdd F).comp M
  have filt : LocalFilter 1 T.toAddMonoidHom := mirror_filter e read E b F
  have bill : q^1*p ≤ B := by simpa using pay
  have same : T.toAddMonoidHom (∑ a, f a) = ∑ a, f a := by
    rw [total]
    exact mirror_fix sync toggle fix E hne b
  have ind := (ess.filter w bit bill filt same).independent
    (fun a => (w a).filtered bit filt) bill
  apply Fintype.linearIndependent_iff.mpr
  intro c rel
  apply Fintype.linearIndependent_iff.mp ind c
  have h := congrArg (mirrorAdd F) rel
  rw [map_sum,map_zero] at h
  simp only [map_smul] at h
  exact h

theorem EndpointSwitch.independent {z : Format (Arena d) K} (sw : EndpointSwitch e z)
    (bit : Single 1 (allBit d K) q) (pay : q*p ≤ B) :
    let := z.finite
    ∃ project : z.alphabet → Bool,
      ∀ g : Fin k → Tensor (Arena d) z.alphabet K, (∑ a, g a) = z.data →
      Essential B g → (∀ a, Within 1 p (g a)) →
      ∀ E : Finset Bool, E.Nonempty → ∀ b : Bool,
        LinearIndependent K (fun a => keepEnds e project E b (g a)) := by
  let := z.finite
  obtain ⟨proj,flip,sync,toggle,_,fix⟩ := sw
  exact ⟨proj,fun _ total ess w => ess.mask_independent w bit pay total sync toggle fix⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
