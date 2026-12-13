import DeltaCircuitAlgebraicComplexity.ValiantGridRowCapacity

/-! Charge the joint span of branch rows to the same endpoint cut of the
actual supplies. Quotienting subtracts the dimension of the shared rows once. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K A : Type} [Field K] [Fintype A] {e : Fin d}
  {x : Tensor (Arena d) A K} {f : Fin k → Tensor (Arena d) A K}
  {p q B : ℝ} {read : A → Bool} {F : Arena d → A → A}

def atLeg (s i : Arena d) : ℝ := if i = s then 0 else 1

theorem legRank_bound [Nonempty A] (s : Arena d) (g : Tensor (Arena d) A K)
    {z : Format (Arena d) K} (loc : Locally z (box g)) :
    Module.finrank K (Submodule.span K (Set.range fun a => legRow s a g)) ≤
      levelRank (atLeg s) 1 z := by
  classical
  let w (a : A) (y : Arena d → A) := Function.update y s a
  have le := read_rank (y := box g) (f := g) loc (atLeg s) 1 w (by
    intro a r r' i hi
    have eq : i = s := by by_contra h; simp [atLeg,h] at hi
    simp [w,eq]
    rfl) (by
    intro a a' y i hi
    have ne : i ≠ s := by rintro rfl; simp [atLeg] at hi
    simp [w,ne]
    rfl)
  rw [Matrix.rank_eq_finrank_span_row] at le
  exact le

theorem jointRows_price [Nonempty A] (s : Arena d) (g : Fin k → Tensor (Arena d) A K)
    (z : Fin k → Format (Arena d) K) (loc : ∀ i, Locally (z i) (box (g i))) :
    Module.finrank K (jointRows s g) ≤ ∑ i, levelRank (atLeg s) 1 (z i) := by
  classical
  let V (i : Fin k) := Submodule.span K (Set.range fun a => legRow s a (g i))
  let P : ((i : Fin k) → V i) →ₗ[K] Tensor (Arena d) A K :=
    { toFun := fun x => ∑ i, (V i).subtype (x i)
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum] }
  have sub : jointRows s g ≤ LinearMap.range P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,a⟩,rfl⟩
    let v : V i := ⟨legRow s a (g i),Submodule.subset_span ⟨a,rfl⟩⟩
    refine ⟨Pi.single i v,?_⟩
    change ∑ j, (V j).subtype ((Pi.single i v : (t : Fin k) → V t) j) = _
    rw [Finset.sum_eq_single i]
    · simp [v]
    · intro j _ ne; simp [Pi.single_eq_of_ne ne]
    · simp
  have h := (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le P)
  rw [Module.finrank_pi_fintype] at h
  exact h.trans (Finset.sum_le_sum fun i _ => legRank_bound s _ (loc i))

theorem row_quotient_price (s : Arena d) (a g u : Fin k → Tensor (Arena d) A K)
    (left : jointRows s a ≤ jointRows s u) (right : jointRows s g ≤ jointRows s u) :
    Module.finrank K (newRows s a g) + Module.finrank K (jointRows s g) ≤
      Module.finrank K (jointRows s u) := by
  let D := jointRows s g
  let U := jointRows s u
  let P := D.mkQ.comp U.subtype
  have sub : newRows s a g ≤ LinearMap.range P := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨⟨v,left hv⟩,rfl⟩
  let inj : D →ₗ[K] LinearMap.ker P :=
    (Submodule.inclusion right).codRestrict _ (fun v => by
      apply LinearMap.mem_ker.mpr
      exact (Submodule.Quotient.mk_eq_zero D).mpr v.property)
  have hi : Function.Injective inj := by
    intro v w eq
    exact Subtype.ext (congrArg (fun t : LinearMap.ker P => t.val.val) eq)
  exact (Nat.add_le_add (Submodule.finrank_mono sub)
    (LinearMap.finrank_le_finrank_of_injective hi)).trans_eq P.finrank_range_add_finrank_ker

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
