import DeltaCircuitAlgebraicComplexity.ValiantWireBlockRank

/-! Compress a local equality readout to evaluations on actual outside
assignments. Both the sample set and its weights precede the block inputs. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

open Module Submodule

def frozen (J : Set E) (F : Table E K w) (z : Input E w) : Table E K w :=
  fun s => F (install J s z)

def sliceDim (J : Set E) (F : Table E K w) :=
  finrank K (span K (Set.range (frozen J F)))

theorem recovery_span (J : Set E) (F : Table E K w)
    (φ : Table E K w →ₗ[K] K)
    (read : ∀ s, φ (reinsert J s F) = onBlock K J s) :
    onBlock K J ∈ span K (Set.range (frozen J F)) := by
  let d (z : Input E w) := φ (Pi.single z (1 : K))
  have rep (G : Table E K w) : φ G = ∑ z, G z * d z := by
    have eq : G = ∑ z, G z • (Pi.single z 1 : Table E K w) := by
      funext t
      simp [Finset.sum_apply,Pi.single_apply]
    conv => lhs; rw [eq,map_sum]
    simp only [d,map_smul,smul_eq_mul]
  have total : onBlock K J = ∑ z, (d z * onBlock K J z) • frozen J F z := by
    funext s
    rw [← read,rep,Finset.sum_apply]
    apply sum_congr rfl
    intro z _
    change onBlock K J z * F (install J s z) * d z = d z * onBlock K J z * F (install J s z)
    rw [mul_comm _ (d z),mul_assoc]
  rw [total]
  exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _
    (subset_span (Set.mem_range_self z))

theorem Least.slice_basis (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty)
    (J : Set E) (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i)) :
    ∃ (T : Type) (_ : Fintype T) (z : T → Input E w) (d : T → K),
      Function.Injective z ∧ Fintype.card T = sliceDim J (portion S o a u v) ∧
      LinearIndependent K (frozen J (portion S o a u v) ∘ z) ∧
      ∀ s, onBlock K J s = ∑ t, d t * portion S o a u v (install J s (z t)) := by
  obtain ⟨φ,_,_,read⟩ := h.block_readout S ne J side locality
  let F := portion S o a u v
  obtain ⟨T,z,inj,same,li⟩ := exists_linearIndependent' K (frozen J F)
  have : Finite T := li.finite
  let ft := Fintype.ofFinite T
  have mem : onBlock K J ∈ span K (Set.range (frozen J F ∘ z)) := by
    rw [same]
    exact recovery_span J F φ read
  obtain ⟨d,eq⟩ := (mem_span_range_iff_exists_fun K).mp mem
  refine ⟨T,ft,z,d,inj,?_,li,fun s => ?_⟩
  · rw [← finrank_span_eq_card li,same]
    rfl
  · simpa only [frozen,Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      using congrFun eq.symm s

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
