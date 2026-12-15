import DeltaCircuitAlgebraicComplexity.ValiantWireSliceCharge

/-! Only selected products pay for misplaced endpoints. The others enter
through the dimension of the actual block slices, after cancellation. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

omit [Fintype E] in
theorem query_block (J : Finset E) (b : E → Fin w) (x y : ↥J → Fin w) :
    onBlock K J (query J b x y) = if x = y then 1 else 0 := by
  unfold onBlock
  congr 1
  apply propext
  constructor
  · intro h
    funext e
    simpa [query,fill,e.property] using h e e.property
  · rintro rfl e _
    rfl

theorem Least.slice_projection (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty)
    (J : Finset E) (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i))
    (rev : I → Bool) :
    w ^ J.card ≤ sliceDim J (portion S o a u v) * ∑ i ∈ S, w ^ leaks J (a i) (rev i) := by
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
    h.slice_charge S ne J side locality (query J o.1) (by
      intro x y
      rw [query_block]
      by_cases e : x = y <;> simp [e])
      (fun i => w ^ leaks J (a i) (rev i)) (fun i _ => query_charge J o (a i) (rev i))

theorem Least.slice_count (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty)
    (J : Finset E) (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i))
    (rev : I → Bool) {b : ℕ} (small : ∀ i ∈ S, leaks J (a i) (rev i) ≤ b)
    (pos : 0 < w) :
    w ^ J.card ≤ sliceDim J (portion S o a u v) * (S.card * w ^ b) := by
  refine (h.slice_projection S ne J side locality rev).trans (Nat.mul_le_mul_left _ ?_)
  simpa only [sum_const,smul_eq_mul] using
    (sum_le_sum (s := S) (f := fun i => w ^ leaks J (a i) (rev i)) (g := fun _ => w ^ b)
      fun i hi => Nat.pow_le_pow_right pos (small i hi))

theorem Least.aligned_count (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty)
    (J : Finset E) (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i))
    (rev : I → Bool) (aligned : ∀ i ∈ S, leaks J (a i) (rev i) = 0) :
    w ^ J.card ≤ sliceDim J (portion S o a u v) * S.card := by
  have z : (∑ i ∈ S, w ^ leaks J (a i) (rev i)) = S.card := by
    calc
      _ = ∑ _i ∈ S, 1 := sum_congr rfl (fun i hi => by rw [aligned i hi,pow_zero])
      _ = _ := by simp
  rw [← z]
  exact h.slice_projection S ne J side locality rev

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
