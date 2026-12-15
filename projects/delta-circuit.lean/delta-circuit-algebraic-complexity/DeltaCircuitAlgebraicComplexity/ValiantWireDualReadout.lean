import DeltaCircuitAlgebraicComplexity.ValiantWireDualFunctional

/-! A single linear readout of actual tables. A representation of the
target need not use all columns with coefficient one. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset Submodule
open scoped Classical

variable {K I J D : Type} [Field K] [Fintype I] [Fintype J] [Fintype D]
  {v w L n b : ℕ} {time : J → ℕ}

theorem Detects.zero [Nonempty J] {F : I → Ends (J × D) (Fin w) → K}
    {φ : (I → K) →ₗ[K] K} (h : Detects time n b F φ) (le : n ≤ w)
    (c : I → K) (zero : mix F c = 0) : φ c = 0 := by
  by_contra nz
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  let a : Ends (J × D) Bool := (fun _ => false,fun e => decide (e.1 = j))
  have legal : ReadAt time a j true (fun k => k = j) := by
    constructor
    · simp [a]
    · simp [a]
    · exact fun _ t => .inl t
    · rfl
  let g : Probe (J × D) K n w := .box fun _ => Fin.castLEEmb le
  have high := h.high c nz g a j true _ legal
  change b < cutRank a (g.linear (mix F c)) at high
  rw [zero,map_zero] at high
  have z : cutRank a (0 : Ends (J × D) (Fin n) → K) ≤ 0 := cutRank_le Separated.zero
  exact Nat.not_lt_zero _ (high.trans_le z)

/-- Extend from the realized subspace, so the answer is independent of
how a table is expressed as a combination of the generators. -/
theorem Detects.lift [Nonempty J] {F : I → Ends (J × D) (Fin w) → K}
    {φ : (I → K) →ₗ[K] K} (h : Detects time n b F φ) (le : n ≤ w) :
    ∃ ψ : (Ends (J × D) (Fin w) → K) →ₗ[K] K, ∀ c, ψ (mix F c) = φ c := by
  let f := mix F
  obtain ⟨s,inv⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩))
  obtain ⟨ψ,ext⟩ := LinearMap.exists_extend (φ.comp s)
  refine ⟨ψ,fun c => ?_⟩
  have same : f (s (f.rangeRestrict c)) = f c :=
    congrArg Subtype.val (LinearMap.congr_fun inv (f.rangeRestrict c))
  have z := h.zero le (s (f.rangeRestrict c) - c) (by
    change f _ = 0
    rw [map_sub,same,sub_self])
  rw [map_sub,sub_eq_zero] at z
  exact (LinearMap.congr_fun ext (f.rangeRestrict c)).trans z

/-- One auxiliary column completes the sum. It is unnecessary to bound
its native rank: the conclusion only controls the original span. -/
theorem readout [Nonempty J] (time : J → ℕ) (b : ℕ)
    (F : I → Ends (J × D) (Fin w) → K) (pos : 0 < v) (grow : 0 < L)
    (small : (Fintype.card I + 1) * b < v ^ Fintype.card D)
    (room : v * L ^ (Fintype.card I + 1) ≤ w) :
    ∃ k < Fintype.card I + 1, ∃ e : Probe (J × D) K (v * L ^ (k+1)) w,
      ∃ ψ : (Ends (J × D) (Fin (v * L ^ (k+1))) → K) →ₗ[K] K, ψ (agree K) = 1 ∧
        ∀ G ∈ span K (Set.range F), ψ (e.run G) ≠ 0 →
          Survives time (v * L ^ k) b (e.run G) := by
  let pad := fun z => agree K z - ∑ i, F i z
  let A : Option I → Ends (J × D) (Fin w) → K := fun o => Option.elim o pad F
  have eq (z) : agree K z = ∑ i, A i z := by
    rw [Fintype.sum_option]
    exact (sub_add_cancel _ _).symm
  obtain ⟨k,hk,e,φ,h⟩ := functional time b A eq pos grow
    (by simpa using small) (by simpa using room)
  obtain ⟨ψ,rep⟩ := h.lift (by rw [pow_succ,← mul_assoc]; exact Nat.le_mul_of_pos_right _ grow)
  let B := fun i => e.run (A i)
  have targetEq : (agree K) = mix B 1 := by
    funext z
    simpa [B,mix,Finset.sum_apply] using e.exact_sum A eq z
  refine ⟨k,by simpa using hk,e,ψ,?_,?_⟩
  · rw [targetEq]
    exact (rep 1).trans h.normalized
  intro G mem nz
  have inA : G ∈ span K (Set.range A) := by
    refine span_mono (s := Set.range F) ?_ mem
    rintro _ ⟨i,rfl⟩
    exact ⟨some i,rfl⟩
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun K).mp inA
  have id : e.run G = mix B c := by
    rw [← hc]
    exact e.mix_run A c
  rw [id] at nz ⊢
  exact h.high c (fun z => nz ((rep c).trans z))

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
