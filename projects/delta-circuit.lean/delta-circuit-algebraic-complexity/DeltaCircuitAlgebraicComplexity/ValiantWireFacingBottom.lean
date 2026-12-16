import DeltaCircuitAlgebraicComplexity.ValiantWireFacingPress

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E : Type} [Field K] [Fintype E] {w : ℕ}

variable {F : Table E K w} {p : Press E K w} {z : Input E w}

structure BottomHit (F : Table E K w) (p : Press E K w) (z : Input E w) : Prop where
  hit : p.run F z ≠ 0
  below : ∀ (q : Press E K w) (x : Input E w),
    (mismatch x).card < (mismatch z).card → q.run F x = 0

theorem bottom_exists (nz : F ≠ 0) : ∃ p z, BottomHit F p z := by
  let pool := univ.filter fun x : Input E w => ∃ q : Press E K w, q.run F x ≠ 0
  obtain ⟨x,hx⟩ := Function.ne_iff.mp nz
  have mem : x ∈ pool := mem_filter.mpr ⟨mem_univ _,.start,hx⟩
  obtain ⟨y,hy,least⟩ := exists_min_image pool (fun v => (mismatch v).card) ⟨x,mem⟩
  obtain ⟨q,hit⟩ := (mem_filter.mp hy).2
  refine ⟨q,y,hit,fun t v less => ?_⟩
  by_contra bad
  exact (not_lt_of_ge (least v (mem_filter.mpr ⟨mem_univ _,t,bad⟩))) less

def putPair (x : Input E w) (e : E) (a b : Fin w) : Input E w :=
  (Function.update x.1 e a,Function.update x.2 e b)

theorem put_short (x : Input E w) {e : E} (he : e ∈ mismatch x) (a : Fin w) :
    (mismatch (putPair x e a a)).card < (mismatch x).card := by
  apply card_lt_card
  refine ⟨?_,fun sub => ?_⟩
  · intro i hi
    by_cases eq : i = e
    · exact eq.symm ▸ he
    · have diff := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,by simpa [putPair,eq] using diff⟩
  · have bad := (mem_filter.mp (sub he)).2
    exact bad (by simp [putPair])

def binaryWeight (K : Type) [Field K] (a b t : Fin w) : K :=
  (if t = a then 1 else 0) + (if t = b then 1 else 0)

theorem binary_sum (a b : Fin w) (f : Fin w → K) :
    (∑ i, binaryWeight K a b i * f i) = f a + f b := by
  simp [binaryWeight,add_mul,ite_mul,sum_add_distrib]

omit [Fintype E] in
theorem pinch_four (e : E) (a b : Fin w) (G : Table E K w) (x : Input E w) :
    pinch e (binaryWeight K a b) G (putPair x e a a) =
    (G (putPair x e a a) + G (putPair x e a b)) +
      (G (putPair x e b a) + G (putPair x e b b)) := by
  rw [pinch_apply,binary_sum,binary_sum,binary_sum]
  simp only [putPair,Function.update_idem]

/-- The same minimal layer works for all choices of the other letters
and every previously chosen contraction, not only at the selected hit. -/
theorem BottomHit.skew (h : BottomHit F p z) (q : Press E K w) (x : Input E w)
    (size : (mismatch x).card ≤ (mismatch z).card)
    {e : E} (he : e ∈ mismatch x) (a b : Fin w) :
    q.run F (putPair x e b a) = -q.run F (putPair x e a b) := by
  have short (t : Fin w) := (put_short x he t).trans_le size
  have eq := h.below (.step q e (binaryWeight K a b)) _ (short a)
  rw [Press.run,pinch_four,h.below q _ (short a),h.below q _ (short b),
    zero_add,add_zero,add_comm] at eq
  exact eq_neg_of_add_eq_zero_left eq

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
