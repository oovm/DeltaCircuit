import DeltaCircuitAlgebraicComplexity.ValiantWireFacingComplement

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E : Type} [Field K] [Fintype E] {w : ℕ}

variable {F : Table E K w} {p : Press E K w} {z : Input E w}

/-- Bill each group only for its rank after the same contraction,
on its own cut. In particular, a group that vanishes contributes zero. -/
theorem probe_cost (p : Press E K w) (z : Input E w) (L : Finset E) (s : E → Bool)
    (G : Table E K w) (c : Ends E Bool) (rev : Bool) :
    (probeMatrix p z L s G).rank ≤
      cutRank c (p.run G ∘ sampleBits z) * 2 ^ leaks L (orient s c) rev := by
  let H := p.run G ∘ sampleBits z
  let o : Input E 2 := (fun _ => 0,fun _ => 0)
  obtain ⟨T,ft,U,V,size,eq⟩ := factor_cut c H (orient s o)
  let B := fun i x y => piece (orient s c) o (U i ∘ orient s) (V i ∘ orient s)
    (query L o.1 x y)
  have one (i : T) : Separated (B i) (2 ^ leaks L (orient s c) rev) :=
    (query_charge L o (orient s c) rev).separated _ _
  have mat : probeMatrix p z L s G = Matrix.of (fun x y => ∑ i, B i x y) := by
    ext x y
    change H (orient s (query L o.1 x y)) = ∑ i, B i x y
    rw [eq]
    simp only [B,piece,Function.comp_apply,orient_splice]
  rw [mat,← show Fintype.card T = cutRank c (p.run G ∘ sampleBits z) from size]
  exact (Separated.sum one).rank_le

variable {I : Type} {S : Finset I} {G : I → Table E K w}

theorem BottomHit.billing (h : BottomHit F p z) (total : F + ∑ i ∈ S, G i = agree K)
    (L : Finset E) (proper : L ⊂ mismatch z) (s : E → Bool)
    (c : I → Ends E Bool) (rev : I → Bool) :
    2^L.card ≤ ∑ i ∈ S, cutRank (c i) (p.run (G i) ∘ sampleBits z) *
      2 ^ leaks L (orient s (c i)) (rev i) := by
  let A := fun i => probeMatrix p z L s (G i)
  have le := (Chain.Live.separated_batch (F := fun i x y => A i x y)
    (r := fun i => (A i).rank) S (fun i _ => factor_rank (A i))).rank_le
  have eq : Matrix.of (fun x y => ∑ i ∈ S, A i x y) =
      probeMatrix p z L s (∑ i ∈ S, G i) := by
    ext x y
    simp only [A,probeMatrix,of_apply,Press.sum,Finset.sum_apply]
  rw [eq,h.complement_rank total L proper s] at le
  exact le.trans (sum_le_sum fun i _ => probe_cost p z L s (G i) (c i) (rev i))

theorem BottomHit.saving (h : BottomHit F p z) (total : F + ∑ i ∈ S, G i = agree K)
    (L : Finset E) (proper : L ⊂ mismatch z) (s : E → Bool)
    (c : I → Ends E Bool) (rev : I → Bool) {d : ℕ}
    (save : ∀ i ∈ S, (d : ℤ) ≤ ∑ e ∈ L, signAt (orient s (c i)) (rev i) e) :
    2^d ≤ ∑ i ∈ S, cutRank (c i) (p.run (G i) ∘ sampleBits z) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^L.card by positivity)
  refine (Nat.mul_le_mul_left _ (h.billing total L proper s c rev)).trans ?_
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm,← pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have bal := sign_sum L (orient s (c i)) (rev i)
  have pos := save i hi
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
