import DeltaCircuitAlgebraicComplexity.ValiantWireFacingMass

/-! In the same exact decomposition, every orientation forces its own
nearly balanced subtotal to have high rank after all cancellations. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}

variable {p : ℕ}

def skew (s : E → Bool) (p : ℕ) (c : Ends E Bool) : Prop :=
  ∃ r : Bool, (p : ℤ) ≤ ∑ e, signAt (orient s c) r e

def band (a : I → Ends E Bool) (s : E → Bool) (p : ℕ) :=
  univ.filter fun i => ¬ skew s p (a i)

theorem band_linked (a : I → Ends E Bool) (s : E → Bool) (p : ℕ) :
    Linked a (band a s p) := by
  intro i hi j same
  simpa [band,same] using (show ¬ skew s p (a i) from (mem_filter.mp hi).2)

theorem band_rank (total : ∀ z, agree K z = ∑ i, piece (a i) o (u i) (v i) z)
    (pos : 0 < w) (s : E → Bool) (p : ℕ) :
    w ^ Fintype.card E ≤
      (univ \ band a s p : Finset I).card * w ^ (Fintype.card E - p) +
      cutRank (face s) (portion (band a s p) o a u v) := by
  let L := (univ : Finset I) \ band a s p
  have ex : ∀ i ∈ L, ∃ r : Bool, (p : ℤ) ≤ ∑ e, signAt (orient s (a i)) r e := by
    intro i hi
    have yes : skew s p (a i) := by simpa [L,band] using hi
    exact yes
  choose! rev save using ex
  have lb := projected_mass (o := o) (a := a) (u := u) (v := v) (side := fun _ => false)
    v L univ (subset_univ _) s rev pos save
  have full : subtotalAt o a u v (fun _ => false) v univ = agree K := by
    funext z
    rw [total,subtotalAt,Finset.sum_apply]
    rfl
  have rest : univ \ L = band a s p := by ext i; simp [L]
  have zero : cutRank (face s) (0 : Table E K w) = 0 := by
    rw [cut_rank,show read s (0 : Table E K w) = 0 from rfl,Matrix.rank_zero]
  rw [full,sub_self,zero,zero_add,rest] at lb
  exact lb

theorem band_dense (total : ∀ z, agree K z = ∑ i, piece (a i) o (u i) (v i) z)
    (pos : 0 < w) (room : p+1 ≤ Fintype.card E)
    (small : Fintype.card I < w^p) (s : E → Bool) :
    (w-1) * w^(Fintype.card E-1) <
      cutRank (face s) (portion (band a s (p+1)) o a u v) := by
  have mass := band_rank total pos s (p+1)
  have few := (card_le_univ (univ \ band a s (p+1))).trans_lt small
  have lt := Nat.mul_lt_mul_of_pos_right few (pow_pos pos (Fintype.card E - (p+1)))
  rw [← pow_add,show p + (Fintype.card E - (p+1)) = Fintype.card E - 1 by omega] at lt
  have eq : w ^ Fintype.card E = (w-1) * w^(Fintype.card E-1) + w^(Fintype.card E-1) := by
    rw [← Nat.succ_mul,show (w-1).succ = w by omega,← pow_succ',
      show Fintype.card E-1+1 = Fintype.card E by omega]
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
