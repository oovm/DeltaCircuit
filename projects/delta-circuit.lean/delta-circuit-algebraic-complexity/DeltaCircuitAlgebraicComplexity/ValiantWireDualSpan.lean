import DeltaCircuitAlgebraicComplexity.ValiantWireDualCore
import DeltaCircuitAlgebraicComplexity.ValiantWireDualPlateau

/-! Take the span in coefficient space. The reads witnessing low rank
can be different for every generating vector. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset Submodule
open scoped Classical

variable {K E I J D : Type} [Field K] [Fintype I] [Fintype J] [Fintype D]
  {v w : ℕ}

def Probe.linear (e : Probe E K v w) :
    (Ends E (Fin w) → K) →ₗ[K] (Ends E (Fin v) → K) where
  toFun := e.run
  map_add' F G := by
    induction e with
    | box => rfl
    | pair => exact compress_add _ _ _ _ _
    | seq a b ha hb => rw [Probe.run,ha,hb]; rfl
  map_smul' c F := by
    change e.run (c • F) = c • e.run F
    induction e with
    | box => rfl
    | pair i le P =>
      funext z
      simp only [Probe.run,formula,Pi.smul_apply,smul_eq_mul,mul_sum]
      refine sum_congr rfl fun t _ => sum_congr rfl fun r _ => ?_
      ring
    | seq a b ha hb => rw [Probe.run,ha,hb]; rfl

def mix (F : I → Ends E (Fin w) → K) : (I → K) →ₗ[K] (Ends E (Fin w) → K) where
  toFun c := ∑ i, c i • F i
  map_add' c d := by simp [add_smul,sum_add_distrib]
  map_smul' a c := by simp [smul_sum,mul_smul]

theorem Probe.mix_run (e : Probe E K v w) (F : I → Ends E (Fin w) → K) (c : I → K) :
    e.run (mix F c) = mix (fun i => e.run (F i)) c := by
  change e.linear (∑ i, c i • F i) = _
  rw [map_sum]
  simp only [map_smul]
  rfl

def Low (time : J → ℕ) (b : ℕ) (F : I → Ends (J × D) (Fin w) → K) : Set (I → K) :=
  {c | ∃ a j s B, ReadAt time a j s B ∧ cutRank a (mix F c) ≤ b}

theorem span_down (time : J → ℕ) (b : ℕ) (F : I → Ends (J × D) (Fin w) → K)
    (g : Probe (J × D) K v w) :
    span K (Low time b F) ≤ span K (Low time b (fun i => g.run (F i))) := by
  apply span_mono
  rintro c ⟨a,j,s,B,read,le⟩
  refine ⟨a,j,s,B,read,?_⟩
  rw [← g.mix_run]
  exact (g.rank _ _).trans le

theorem scale_rank [Fintype E] (a : Ends E Bool) (c : K) (G : Ends E (Fin w) → K) :
    cutRank a (c • G) ≤ cutRank a G := by
  obtain ⟨T,ft,u,v,cost,eq⟩ := factor_rank (fun x y => G (splice a x y))
  apply cutRank_le
  refine ⟨T,ft,fun i x => c * u i x,v,cost,fun x y => ?_⟩
  change c * G (splice a x y) = _
  have split : G (splice a x y) = ∑ i, u i x * v i y := eq x y
  rw [split,mul_sum]
  exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

/-- If the all-ones vector were in the span, a basis of at most |I|
low combinations would already reconstruct every entry of equality. -/
theorem outside (time : J → ℕ) (b : ℕ) (F : I → Ends (J × D) (Fin w) → K)
    (eq : ∀ z, agree K z = ∑ i, F i z) (pos : 0 < w)
    (small : Fintype.card I * b < w ^ Fintype.card D) :
    (1 : I → K) ∉ span K (Low time b F) := by
  intro inside
  let f : ↥(Low time b F) → I → K := Subtype.val
  obtain ⟨T,p,_,same,li⟩ := exists_linearIndependent' K f
  have : Finite T := li.finite
  let _ := Fintype.ofFinite T
  have size : Fintype.card T ≤ Fintype.card I := by
    simpa only [Module.finrank_pi] using li.fintype_card_le_finrank
  have mem : (1 : I → K) ∈ span K (Set.range (f ∘ p)) := by
    rw [same]
    simpa only [f,Subtype.range_val] using inside
  obtain ⟨c,rep⟩ := (mem_span_range_iff_exists_fun K).mp mem
  let G := fun t => c t • mix F (f (p t))
  have totalG (z) : agree K z = ∑ t, G t z := by
    have h := congrArg (mix F) rep
    rw [map_sum] at h
    simp only [map_smul,Function.comp_apply] at h
    rw [eq]
    simpa [G,mix,Finset.sum_apply] using congrFun h.symm z
  obtain ⟨t,high⟩ := common_subtotal time G totalG pos (fun _ => b)
    (by simpa using (Nat.mul_le_mul_right b size).trans_lt small)
  obtain ⟨a,j,s,B,read,le⟩ := (p t).property
  have h := high a j s B read
  have scale := scale_rank a (c t) (mix F (f (p t)))
  exact (not_lt_of_ge (scale.trans le)) h

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
