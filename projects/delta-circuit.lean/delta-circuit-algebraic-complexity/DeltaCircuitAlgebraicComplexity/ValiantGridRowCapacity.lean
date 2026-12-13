import DeltaCircuitAlgebraicComplexity.ValiantGridLegRowSpan

/-! Only occupied row labels contribute to the quotient. A dependence
of their projected rows would be realized by actual one-site matrices. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K A : Type} [Field K] [Fintype A] {e : Fin d}
  {x : Tensor (Arena d) A K} {f : Fin k → Tensor (Arena d) A K}
  {p q B : ℝ} {read : A → Bool} {F : Arena d → A → A}

def newRows (s : Arena d) (a g : Fin k → Tensor (Arena d) A K) :=
  (jointRows s a).map (jointRows s g).mkQ

theorem row_capacity (s : Arena d) (a g : Fin k → Tensor (Arena d) A K)
    (ind : LinearIndependent K
      ((LinearMap.range (JointResponse.poolMap fun i => legMap s (g i))).mkQ ∘ a))
    (P : A → Prop) [Fintype {b // P b}]
    (supp : ∀ i b, ¬ P b → legRow s b (a i) = 0) :
    k ≤ Fintype.card {b // P b} * Module.finrank K (newRows s a g) := by
  classical
  let W := jointRows s g
  let V := newRows s a g
  let U := LinearMap.range (JointResponse.poolMap fun i => legMap s (g i))
  let y (i : Fin k) (b : {b // P b}) : V :=
    ⟨W.mkQ (legRow s b.val (a i)),⟨_,Submodule.subset_span ⟨(i,b.val),rfl⟩,rfl⟩⟩
  have independent : LinearIndependent K y := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h
    apply Fintype.linearIndependent_iff.mp ind c
    have mem : (∑ i, c i • a i) ∈ U := by
      apply (mem_leg_pool s g _).mpr
      intro b
      rw [map_sum]
      simp only [map_smul]
      by_cases hb : P b
      · have eq := congrFun h (⟨b,hb⟩ : {b // P b})
        rw [Finset.sum_apply] at eq
        have v := congrArg V.subtype eq
        apply (Submodule.Quotient.mk_eq_zero W).mp
        change W.mkQ _ = 0
        rw [map_sum]
        simp only [map_sum,Pi.smul_apply,map_smul,Pi.zero_apply,map_zero] at v ⊢
        exact v
      · simp [fun i => supp i b hb]
    have hz : U.mkQ (∑ i, c i • a i) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr mem
    rw [map_sum] at hz
    simp only [map_smul] at hz
    exact hz
  have bound := independent.fintype_card_le_finrank
  rw [Fintype.card_fin,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    smul_eq_mul] at bound
  exact bound

theorem MatchedIndependent.capacity {s b : Bool}
    (h : MatchedIndependent e read f s b) [Fintype {v // read v = b}] :
    let u := fun i => keepEnds e read {!s} b (f i)
    let a := fun i => keepEnds e read {s} b (u i)
    let g := fun i => keepEnds e read {s} (!b) (u i)
    k ≤ Fintype.card {v // read v = b} *
      Module.finrank K (newRows (tipAt e s) a g) := by
  let u := fun i => keepEnds e read {!s} b (f i)
  refine row_capacity (tipAt e s) (fun i => keepEnds e read {s} b (u i))
    (fun i => keepEnds e read {s} (!b) (u i)) h (fun v => read v = b) ?_
  intro i v hv
  funext y
  change keepEnds e read {s} b (u i) (Function.update y (tipAt e s) v) = 0
  rw [keep_one,Function.update_self,ite_eq_right hv]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
