import DeltaCircuitAlgebraicComplexity.ValiantSweepThreeSeparation

/-! Group by the entire predicate of allowed cuts before measuring
cost. A hard subtotal cannot be supplied by two cancelling copies. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J B Q K : Type} [Field K] [Fintype Q] {d m n t h : ℕ}
  {c e : Side} {a b : Q}

theorem three_fiber [Fintype J] (label : J → B) {f : J → Ports Q d → K}
    (root : c 0 = true) (mid : m ≤ (boundary c d).card) (left : m ≤ (boundary e d).card)
    (right : m ≤ (boundary (turnCut c e) d).card) (hd : m ≤ d)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, f i z)
    (gap : 50 * (Fintype.card J * n)^8 < Fintype.card Q ^ m) :
    ∃ j, ¬ ThreeRead c e n (subtotal f (univ.filter fun i => label i = label j)) := by
  let D := univ.image label
  let F := fun b : ↥D => subtotal f (univ.filter fun i => label i = b.val)
  have same (z) : target K (List.range (d+1)) a b (input a b z) = ∑ i, F i z := by
    rw [eq]
    change _ = ∑ i : ↥D, subtotal f (univ.filter fun k => label k = i.val) z
    rw [sum_coe_sort D (fun i => subtotal f (univ.filter fun k => label k = i) z)]
    symm
    exact sum_fiberwise_of_maps_to (fun i hi => mem_image.mpr ⟨i,hi,rfl⟩) (fun k => f k z)
  by_contra! low
  have cheap (i : ↥D) : ThreeRead c e n (F i) := by
    obtain ⟨j,_,hj⟩ := mem_image.mp i.property
    unfold F
    rw [← hj]
    exact low j
  have cnt : Fintype.card ↥D ≤ Fintype.card J := by
    rw [Fintype.card_coe]
    exact card_image_le.trans (by rw [card_univ])
  exact gap.not_ge ((three_cover_bound root mid left right hd same cheap).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right n cnt) 8)))

def sameBlock (j : Atom d t) := univ.filter fun i : Atom d t => Fits i = Fits j

theorem block_near (x : Q) {f : Atom d t → Ports Q d → K} (pure : Pure f) (j : Atom d t)
    {u v : Side} (ok : Fits j u) (near : transfer d v u ≤ h) :
    Readable v (Fintype.card (Atom d t) * Fintype.card Q ^ h) (subtotal f (sameBlock j)) := by
  let _ : Nonempty Q := ⟨x⟩
  have one (i) (hi : i ∈ sameBlock j) : Readable v (Fintype.card Q ^ h) (f i) := by
    have ok' : Fits i u := by rw [(mem_filter.mp hi).2]; exact ok
    exact ⟨_,Nat.pow_le_pow_right Fintype.card_pos near,move_one x v (pure i u ok')⟩
  obtain ⟨r,le,cost⟩ := read_batch _ one
  exact ⟨r,le.trans (Nat.mul_le_mul_right _ (card_le_univ _)),cost⟩

theorem three_blocks {f : Atom d t → Ports Q d → K} (pure : Pure f)
    (root : c 0 = true) (mid : m ≤ (boundary c d).card) (left : m ≤ (boundary e d).card)
    (right : m ≤ (boundary (turnCut c e) d).card) (hd : m ≤ d)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, f i z)
    (gap : let G := Fintype.card (Atom d t)
           50 * (G * (G * Fintype.card Q ^ h))^8 < Fintype.card Q ^ m) :
    ∃ j, ¬ ThreeRead c e (Fintype.card (Atom d t) * Fintype.card Q ^ h)
        (subtotal f (sameBlock j)) ∧
      ∀ u, Fits j u → h < transfer d c u ∧ h < transfer d e u ∧ h < transfer d (turnCut c e) u := by
  obtain ⟨j,hard⟩ := three_fiber Fits root mid left right hd eq gap
  refine ⟨j,hard,fun u ok => ?_⟩
  exact ⟨lt_of_not_ge fun le => hard (.inr (.inl (block_near a pure j ok le))),
    lt_of_not_ge fun le => hard (.inl (block_near a pure j ok le)),
    lt_of_not_ge fun le => hard (.inr (.inr (block_near a pure j ok le)))⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
