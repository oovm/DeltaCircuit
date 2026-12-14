import DeltaCircuitAlgebraicComplexity.ValiantFormulaProbes
import DeltaCircuitAlgebraicComplexity.ValiantChainComplete

/-! A ceiling on this entire first-order test, independent of the number of
directions and the number of sample points. The same input direction must
be used at every point of one bank. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.ProbeSpace
open MvPolynomial Module Submodule TrivSqZeroExt Finset
open scoped Classical

variable {K I J G σ : Type} [Field K] [Fintype σ]

/-- All columns factor through one common list of scalar sensitivities. -/
theorem factor (u : σ → Profile K I J) (p : MvPolynomial σ K) :
    ∃ a : σ → I → K, ∀ i j, (aeval u p i).snd j = ∑ z, (u z i).snd j * a z i := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,fun i j => ?_⟩
    rw [aeval_C]
    change (0 : K) = _
    simp
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,fun i j => by simp [ha,hb,mul_add,sum_add_distrib]⟩
  | mul_X p x hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨fun z i => (if z = x then (aeval u p i).fst else 0) + (u x i).fst * a z i,
      fun i j => ?_⟩
    rw [map_mul,aeval_X,Pi.mul_apply,snd_mul,op_smul_eq_smul,Pi.add_apply,
      Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,ha,mul_sum]
    simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    congr 1
    · exact mul_comm _ _
    · exact sum_congr rfl (fun z _ => mul_left_comm _ _ _)

theorem bank_bound [Fintype I] (u : σ → Profile K I J)
    (fixed : ∀ z, ∃ v, ∀ i, (u z i).snd = v) (p : MvPolynomial σ K) :
    charge (aeval u p) ≤ Fintype.card σ + 2 := by
  choose v hv using fixed
  obtain ⟨a,h⟩ := factor u p
  let f : Option (Option σ) → I → K :=
    fun z => z.elim 1 (fun y => y.elim (value (aeval u p)) a)
  let U := span K (Set.range f)
  have gen (z) : f z ∈ U := subset_span ⟨z,rfl⟩
  have inc : space (aeval u p) ≤ U := by
    apply space_le (gen none) (gen (some none))
    intro j
    have eq : column (aeval u p) j = ∑ z, v z j • a z := by
      funext i
      simp [column,h,hv]
    rw [eq]
    exact U.sum_mem (fun z _ => U.smul_mem _ (gen (some (some z))))
  refine (charge_le _).trans ((finrank_mono inc).trans ?_)
  have bound : finrank K U ≤ Fintype.card (Option (Option σ)) := finrank_range_le_card f
  simpa [Nat.add_assoc] using bound

omit [Fintype σ] in
theorem flat_eval (u : σ → Profile K I J) (fixed : ∀ z, Flat (u z)) (p : MvPolynomial σ K) :
    Flat (aeval u p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C]
    exact ⟨algebraMap K (Jet K J) c,fun _ => rfl⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,fun i => by simp [ha,hb]⟩
  | mul_X p x hp =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := fixed x
    exact ⟨a*b,fun i => by simp [ha,hb]⟩

theorem ceiling [Fintype I] [Fintype G] {u : G → σ → Profile K I J}
    (sel : Selects u) (p : MvPolynomial σ K) :
    score u p ≤ Fintype.card σ * (Fintype.card σ + 2) := by
  choose bank localJet other using sel
  have fixed (g : G) (z : σ) : ∃ v, ∀ i, (u g z i).snd = v := by
    by_cases h : g = bank z
    · subst g
      exact localJet z
    obtain ⟨a,ha⟩ := other z g h
    exact ⟨a.snd,fun i => by rw [ha]⟩
  unfold score
  rw [← sum_subset (subset_univ (univ.image bank)) (by
    intro g _ out
    have miss (z : σ) : g ≠ bank z := fun eq => out (mem_image.mpr ⟨z,mem_univ _,eq.symm⟩)
    exact (flat_eval _ (fun z => other z g (miss z)) p).free)]
  have size : (univ.image bank).card ≤ Fintype.card σ := card_image_le.trans (card_univ.le)
  apply le_trans (sum_le_card_nsmul _ _ _ (fun g _ => bank_bound _ (fixed g) p))
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ size

end DeltaCircuit.AlgebraicComplexity.Valiant.ProbeSpace
