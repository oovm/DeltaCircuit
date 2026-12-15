import DeltaCircuitAlgebraicComplexity.ValiantWireTimed
import DeltaCircuitAlgebraicComplexity.ValiantWireReroute

/-! Each original cut pays only for endpoints that change sides.
The total charge is tested on each layer separately. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset Reroute
open scoped Classical

variable {K J D I : Type} [Field K] [Fintype I] [Fintype J] [Fintype D] {w : ℕ}
  {c r : I → Ends (J × D) Bool} {o : Ends (J × D) (Fin w)}
  {time : J → ℕ} {d : I → J} {b : I → Bool} {B : I → J → Prop}

def layerCost (c r : I → Ends (J × D) Bool) (w : ℕ)
    (time : J → ℕ) (d : I → J) (k : ℕ) : ℕ :=
  ∑ i, if time (d i) = k then w ^ changed (c i) (r i) else 0

omit [Fintype J] [Fintype D] in
theorem tagged_layer_size (T : I → Type) [∀ i, Fintype (T i)] (g : I → ℕ) (k : ℕ) :
    Fintype.card {p : Σ i, T i // g p.1 = k} =
      ∑ i, if g i = k then Fintype.card (T i) else 0 := by
  rw [Fintype.card_subtype,card_filter,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  by_cases h : g i = k <;> simp [h]

omit [Fintype J] [Fintype D] in
theorem Realizes.copies {E : Type} [Fintype E] {a : I → Ends E Bool}
    {z : Ends E (Fin w)} (h : Realizes K a z) (target : I → Ends E Bool) :
    ∃ (T : I → Type) (_ : ∀ i, Fintype (T i)),
      (∀ i, Fintype.card (T i) = w ^ changed (a i) (target i)) ∧
      Realizes K (fun p : Σ i, T i => target p.1) z :=
  ⟨fun i => Tag (a i) (target i) (Fin w),fun _ => inferInstance,
    fun _ => Reroute.card _ _,h.reroute target⟩

theorem Realizes.weighted (h : Realizes K c o) (plan : Timed r time d b B) :
    ∃ k, w ^ Fintype.card D ≤ layerCost c r w time d k := by
  obtain ⟨T,ft,count,routed⟩ := h.copies r
  have next : Timed (fun p : Σ i, T i => r p.1) time (fun p => d p.1)
      (fun p => b p.1) (fun p => B p.1) :=
    ⟨fun p => plan.rows p.1,fun p => plan.block p.1,
      fun p => plan.cols p.1,fun p => plan.seen p.1⟩
  obtain ⟨k,le⟩ := routed.timed next
  have size := tagged_layer_size T (fun i => time (d i)) k
  refine ⟨k,le.trans_eq (size.trans ?_)⟩
  unfold layerCost
  apply sum_congr rfl
  intro i _
  rw [count i]

theorem unit_of_weighted (plan : Timed r time d b B)
    (small : ∀ k, layerCost c r w time d k < w ^ Fintype.card D) :
    (1 : Equations I (J × D) w) ∈ relations c o := by
  apply unit_iff_no_finite_solution.mpr
  intro L _ _ h
  obtain ⟨k,le⟩ := h.weighted plan
  exact (not_lt_of_ge le) (small k)

theorem Realizes.layer_bound (h : Realizes K c o) (plan : Timed r time d b B)
    {p : ℕ} (pos : 0 < w) (slack : ∀ i, p + changed (c i) (r i) ≤ Fintype.card D) :
    ∃ k, w ^ p ≤ Fintype.card {i : I // time (d i) = k} := by
  obtain ⟨k,le⟩ := h.weighted plan
  refine ⟨k,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < w ^ Fintype.card D from pow_pos pos _)
  refine (Nat.mul_le_mul_left (w ^ p) le).trans ?_
  unfold layerCost
  rw [Fintype.card_subtype,card_filter,mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  by_cases e : time (d i) = k
  · simp only [e,↓reduceIte,one_mul,← pow_add]
    exact Nat.pow_le_pow_right pos (slack i)
  · simp [e]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
