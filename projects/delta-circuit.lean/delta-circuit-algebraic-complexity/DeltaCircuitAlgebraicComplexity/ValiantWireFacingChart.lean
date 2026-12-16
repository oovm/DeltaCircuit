import DeltaCircuitAlgebraicComplexity.ValiantWireFacingAxes

/-! Extend the common test space by actual coordinate vectors. The
same coordinates recover every matrix annihilating it on both sides. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}

open Module Submodule

variable {X T : Type} [Fintype X] [DecidableEq X] [Fintype T]

def Charts (W : Submodule K (X → K)) (j : T → X) (d : X → T → K) : Prop :=
  ∀ x, (Pi.single x (1 : K) - ∑ t, d x t • Pi.single (j t) (1 : K) : X → K) ∈ W

theorem choose_chart (W : Submodule K (X → K)) :
    ∃ (T : Type) (_ : Fintype T) (j : T → X) (d : X → T → K),
      Function.Injective j ∧ Fintype.card T + finrank K W = Fintype.card X ∧ Charts W j d := by
  let b := fun i : X => W.mkQ (Pi.single i (1 : K))
  obtain ⟨T,j,inj,eq,li⟩ := exists_linearIndependent' K b
  let _ := Fintype.ofInjective j inj
  have full : span K (Set.range b) = ⊤ := by
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨x,rfl⟩ := W.mkQ_surjective z
    have id : ∑ i : X, x i • (Pi.single i 1 : X → K) = x := by
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    rw [← id,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (subset_span (Set.mem_range_self (f := b) i))
  have dim := W.finrank_quotient_add_finrank
  rw [finrank_pi] at dim
  have card : Fintype.card T + finrank K W = Fintype.card X := by
    rw [← finrank_span_eq_card li,eq,full,finrank_top]
    exact dim
  have rep (x : X) : ∃ d : T → K, ∑ t, d t • b (j t) = b x := by
    apply (mem_span_range_iff_exists_fun K (v := b ∘ j)).mp
    rw [eq]
    exact subset_span (Set.mem_range_self _)
  choose d hd using rep
  refine ⟨T,inferInstance,j,d,inj,card,fun x => ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero]
  change W.mkQ _ = 0
  rw [map_sub,map_sum]
  simp only [map_smul]
  exact sub_eq_zero.mpr (hd x).symm

variable {W : Submodule K (X → K)} {j : T → X} {d : X → T → K}

theorem Charts.expand (h : Charts W j d) (f : (X → K) →ₗ[K] K)
    (kill : ∀ x ∈ W, f x = 0) (x : X) :
    f (Pi.single x 1) = ∑ t, d x t * f (Pi.single (j t) 1) := by
  have zero := kill _ (h x)
  rw [map_sub,map_sum,sub_eq_zero] at zero
  simpa only [map_smul,smul_eq_mul] using zero

theorem Charts.reconstruct (h : Charts W j d) (M : Matrix X X K)
    (kill : ∀ z ∈ W, M *ᵥ z = 0 ∧ z ᵥ* M = 0) (x y : X) :
    M x y = ∑ t, d x t * ∑ r, d y r * M (j t) (j r) := by
  let l : (X → K) →ₗ[K] K := (LinearMap.proj y).comp Mᵀ.mulVecLin
  have first := h.expand l (fun z hz => by
    simp [l,Matrix.mulVec_transpose,(kill z hz).2]) x
  have row (i : X) : l (Pi.single i 1) = M i y := by
    simp [l,Matrix.mulVec, dotProduct,Pi.single_apply]
  simp only [row] at first
  rw [first]
  refine sum_congr rfl fun t _ => congrArg (fun a => d x t * a) ?_
  let r : (X → K) →ₗ[K] K := (LinearMap.proj (j t)).comp M.mulVecLin
  have second := h.expand r (fun z hz => by simp [r,(kill z hz).1]) y
  have col (i : X) : r (Pi.single i 1) = M (j t) i := by
    simp [r,Matrix.mulVec,dotProduct,Pi.single_apply]
  simpa only [col] using second

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
