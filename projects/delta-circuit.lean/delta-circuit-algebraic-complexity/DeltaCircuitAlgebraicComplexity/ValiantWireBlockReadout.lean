import DeltaCircuitAlgebraicComplexity.ValiantWireReinsert

/-! The same functional recovers the entire local equality table from
the subtotal that remains after removing the one-sided readers. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

def portion (S : Finset I) (o : Input E w) (a : I → Ends E Bool)
    (u v : I → Table E K w) := ∑ i ∈ S, piece (a i) o (u i) (v i)

theorem Least.install_gap (h : Least m o a u v) (S : Finset I) (J : Set E)
    (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i))
    (s : Input E w) :
    onBlock K J s • agree K - reinsert J s (portion S o a u v) ∈
      outside S o a u v side := by
  have eq : agree K = ∑ i, piece (a i) o (u i) (v i) := by
    funext z
    rw [Finset.sum_apply,h.total]
  rw [← reinsert_agree,← map_sub,eq,← sum_sdiff (subset_univ S)]
  unfold portion
  rw [add_sub_cancel_right,map_sum]
  refine ⟨fun i => reinsert J s (if side i then u i else v i),?_⟩
  apply sum_congr rfl
  intro i hi
  exact (reinsert_piece J s _ _ _ _ (locality i (mem_sdiff.mp hi).2)).symm

theorem Least.block_readout (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty)
    (J : Set E) (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i)) :
    ∃ φ : Table E K w →ₗ[K] K, φ (agree K) = 1 ∧
      outside S o a u v side ≤ LinearMap.ker φ ∧
      ∀ s, φ (reinsert J s (portion S o a u v)) = onBlock K J s := by
  obtain ⟨i,hi⟩ := ne
  obtain ⟨φ,t⟩ := h.private_test i side
  have kill : outside S o a u v side ≤ LinearMap.ker φ := by
    rintro _ ⟨f,rfl⟩
    apply LinearMap.mem_ker.mpr
    change φ (∑ j ∈ univ \ S, replace (a j) o (u j) (v j) (side j) (f j)) = 0
    rw [map_sum]
    apply sum_eq_zero
    intro j hj
    exact t.kill j (fun e => (mem_sdiff.mp hj).2 (e.symm ▸ hi)) _
  refine ⟨φ,t.norm,kill,fun s => ?_⟩
  have z := LinearMap.mem_ker.mp (kill (h.install_gap S J side locality s))
  rw [map_sub,map_smul,t.norm,smul_eq_mul,mul_one,sub_eq_zero] at z
  exact z.symm

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
