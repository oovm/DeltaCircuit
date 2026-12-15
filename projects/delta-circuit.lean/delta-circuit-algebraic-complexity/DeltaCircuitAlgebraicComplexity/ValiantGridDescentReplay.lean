import DeltaCircuitAlgebraicComplexity.ValiantGridDescentIntegral

/-! Lift every local decoder and every cancellation to one finitely generated subalgebra. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
open Finset
open scoped Classical

variable {d : ℕ} {A E : Type} [Fintype A] [Field E] {r c : ℝ}

/-- The arithmetic of one decoder uses only an ordinary commutative ring. -/
def decode {R : Type} [CommRing R] (w : Format (Arena d) ℕ)
    (L : Arena d → w.alphabet → A → R) : Tensor (Arena d) A R :=
  let := w.finite
  fun y => ∑ x, (w.data x : R) * ∏ i, L i (x i) (y i)

omit [Fintype A] in
theorem decode_map {R : Type} [CommRing R] (w : Format (Arena d) ℕ)
    (L : Arena d → w.alphabet → A → R) (f : R →+* E) :
    let := w.finite
    f ∘ decode w L = action (A := w.alphabet) (readNat E w).data (fun i x y => f (L i x y)) := by
  let := w.finite
  funext y
  simp only [Function.comp_apply,decode,action,readNat,map_sum,map_mul,map_natCast,map_prod]

def Replay (B : Type) [CommRing B] [Algebra B E] (c : ℝ)
    (x : Tensor (Arena d) A E) (r : ℝ) : Prop :=
  ∃ U : Finset E, ∀ R : Subalgebra B E, (↑U : Set E) ⊆ R →
    ∃ u : Tensor (Arena d) A R, R.val ∘ u = x ∧
      ∀ (L : Type) [Field L] (f : R →+* L), Flat d L c A (f ∘ u) r

theorem replay_term (B : Type) [CommRing B] [Algebra B E] {v : Format (Arena d) E}
    {x : Tensor (Arena d) A E} (stock : Stock d E c v r) (loc : Locally v (box x)) :
    Replay B c x r := by
  obtain ⟨w,rfl,all⟩ := stock_nat stock
  let := w.finite
  change Restricts (A := w.alphabet) (readNat E w).data x at loc
  obtain ⟨M,rfl⟩ := loc
  let U := univ.image (fun z : Arena d × w.alphabet × A => M z.1 z.2.1 z.2.2)
  refine ⟨U,fun R inc => ?_⟩
  let T : Arena d → w.alphabet → A → R := fun i a b =>
    ⟨M i a b,inc (mem_image.mpr ⟨(i,a,b),mem_univ _,rfl⟩)⟩
  refine ⟨decode w T,decode_map w T R.val.toRingHom,fun L _ f => ?_⟩
  rw [decode_map]
  exact .term (all L) ⟨fun i x y => f (T i x y),rfl⟩

theorem replay_flat (B : Type) [CommRing B] [Algebra B E]
    {x : Tensor (Arena d) A E} (h : Flat d E c A x r) : Replay B c x r := by
  induction h with
  | zero =>
    refine ⟨∅,fun R _ => ⟨0,funext fun _ => map_zero R.val,fun L _ f => ?_⟩⟩
    rw [show f ∘ (0 : Tensor (Arena d) A R) = 0 from funext fun _ => map_zero f]
    exact .zero
  | term s loc => exact replay_term B s loc
  | plus _ _ l k =>
    obtain ⟨U,hu⟩ := l
    obtain ⟨V,hv⟩ := k
    refine ⟨U ∪ V,fun R inc => ?_⟩
    obtain ⟨u,rfl,fu⟩ := hu R (fun _ hx => inc (mem_union_left _ hx))
    obtain ⟨v,rfl,fv⟩ := hv R (fun _ hx => inc (mem_union_right _ hx))
    refine ⟨u+v,funext fun _ => map_add R.val _ _,fun L _ f => ?_⟩
    rw [show f ∘ (u+v) = f ∘ u + f ∘ v from funext fun _ => map_add f _ _]
    exact .plus (fu L f) (fv L f)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
