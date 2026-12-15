import DeltaCircuitAlgebraicComplexity.ValiantSweepLocalAccuracy

/-! The centre is prescribed. Local and central approximations can
be different functions. Accurate cheap answers must then disagree on
many legal paths, even after summing over the batches. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {I W K : Type} [Field K] [Fintype W] [Fintype I] {d p r b : ℕ}
  {A : I → Finset (Fin d)} {S : Finset (Fin d)} {c : Side}
  {F H U V : I → Ports W d → K}

theorem sum_live_le (f : I → Ports W d → K) :
    (live line (fun z => ∑ i, f i z)).card ≤ ∑ i, (live line (f i)).card := by
  have sub : live line (fun z => ∑ i, f i z) ⊆ univ.biUnion (fun i => live line (f i)) := by
    intro x hx
    obtain ⟨i,hi,h⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact (card_le_card sub).trans card_biUnion_le

theorem local_disagreement
    (rich : Fintype.card W^d < 2*(live line (fun z => ∑ i, H i z)).card)
    (centre : 2*(2*(Fintype.card I+1))*(live line (fun z => ∑ i, U i z)).card ≤ Fintype.card W^d)
    (own : ∀ i, 2*(2*(Fintype.card I+1))*(live line (H i - V i)).card ≤ Fintype.card W^d) :
    Fintype.card W^d < 4*(live line (fun z => ∑ i, (V i - U i) z)).card := by
  let q := Fintype.card I
  let X := live line (fun z => ∑ i, H i z)
  let Y := live line (fun z => ∑ i, U i z)
  let Z := live line (fun z => ∑ i, (V i - U i) z)
  let E := live line (fun z => ∑ i, (H i - V i) z)
  have sub : X ⊆ E ∪ Y ∪ Z := by
    intro x hx
    by_contra bad
    simp only [X,E,Y,Z,live,mem_union,mem_filter,mem_univ,true_and,Pi.sub_apply,
      sum_sub_distrib,not_or,ne_eq,not_not] at hx bad
    exact hx (((sub_eq_zero.mp bad.1.1).trans (sub_eq_zero.mp bad.2)).trans bad.1.2)
  have cov : X.card ≤ E.card + Y.card + Z.card := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have small : 2*(2*(q+1))*E.card ≤ q * Fintype.card W^d := by
    apply (Nat.mul_le_mul_left _ (sum_live_le (fun i => H i - V i))).trans
    rw [mul_sum]
    simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum (s := univ) (fun i _ => own i)
  have total := Nat.add_le_add small centre
  change 2*(2*(q+1))*E.card + 2*(2*(q+1))*Y.card ≤ q * Fintype.card W^d + Fintype.card W^d at total
  have loss : 4*(E.card+Y.card) ≤ Fintype.card W^d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q+1 by omega)
    convert total using 1 <;> ring
  change Fintype.card W^d < 2*X.card at rich
  change Fintype.card W^d < 4*Z.card
  omega

def FitsWindow (S : Finset (Fin d)) (c : Side) (b p r : ℕ) (F U : Ports W d → K) :=
  WindowLow S c b U ∧ Accurate S p r F U

theorem separated_windows {e : Side}
    (quiet : ∀ z, Off z → ∑ i, F i z = 0)
    (rich : Fintype.card W^d < 2*(live line (fun z => ∑ i, H i z)).card)
    (same : ∀ i z, Off z → H i z = F i z)
    (native : ∀ i, WindowLow (A i) c b (H i))
    (cross : ∀ i, A i ⊆ across d c) (size : ∀ i, 4*p+2+r ≤ (A i).card)
    (sub : S ⊆ across d e) (sz : 4*p+2+r ≤ S.card)
    (cap : b+b ≤ Fintype.card W^p) (budget : Fintype.card I*b ≤ Fintype.card W^p)
    (few : 2*(Fintype.card I+1) ≤ Fintype.card W^p) (wide : 32+8*2^d ≤ Fintype.card W)
    (own : ∀ i, FitsWindow (A i) c b p r (F i) (V i))
    (centre : ∀ i, FitsWindow S e b p r (F i) (U i)) :
    Fintype.card W^d < 4*(live line (fun z => ∑ i, (V i - U i) z)).card := by
  apply local_disagreement rich
  · apply sparse_diagonal sub sz _ few wide
    · exact (Accurate.total (fun i => (centre i).2) quiet).trans (Nat.mul_le_mul_right _ (by omega))
    · obtain ⟨t,le,h⟩ := WindowLow.sum (g := U) univ (fun i _ => (centre i).1)
      rw [card_univ] at le
      exact ⟨t,le.trans (Nat.mul_le_mul_left _ budget),h⟩
  · intro i
    apply sparse_diagonal (cross i) (size i) _ few wide
    · exact ((own i).2.difference (same i)).trans (Nat.le_mul_of_pos_left _ (by omega))
    · obtain ⟨t,le,h⟩ := (native i).sub (own i).1
      exact ⟨t,le.trans (Nat.mul_le_mul_left _ cap),h⟩

def Incompatible (A S : Finset (Fin d)) (c e : Side) (b p r q : ℕ)
    (f : Ports W d → K) : Prop :=
  ∀ v u, FitsWindow A c b p r f v → FitsWindow S e b p r f u →
    Fintype.card W^d < 4*q*(live line (v - u)).card

theorem fits_self {f h : Ports W d → K} (cost : WindowLow S c b h)
    (same : ∀ z, Off z → h z = f z) : FitsWindow S c b p r f h := by
  refine ⟨cost,fun T _ _ => ?_⟩
  have empty : missesOn f h T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨off,_,ne⟩ := (mem_filter.mp hz).2
    exact ne (same z off).symm
  simp [empty]

theorem Incompatible.different {f h : Ports W d → K} {q : ℕ}
    (hard : Incompatible S S c c b p r q f) (fit : FitsWindow S c b p r f h) : False := by
  have bad := hard h h fit fit
  simp [live] at bad

theorem fixed_disagreement {e : Side}
    (quiet : ∀ z, Off z → ∑ i, F i z = 0)
    (rich : Fintype.card W^d < 2*(live line (fun z => ∑ i, H i z)).card)
    (same : ∀ i z, Off z → H i z = F i z)
    (native : ∀ i, WindowLow (A i) c b (H i))
    (cross : ∀ i, A i ⊆ across d c) (size : ∀ i, 4*p+2+r ≤ (A i).card)
    (sub : S ⊆ across d e) (sz : 4*p+2+r ≤ S.card)
    (cap : b+b ≤ Fintype.card W^p) (budget : Fintype.card I*b ≤ Fintype.card W^p)
    (few : 2*(Fintype.card I+1) ≤ Fintype.card W^p) (wide : 32+8*2^d ≤ Fintype.card W) :
    ∃ i, Incompatible (A i) S c e b p r (Fintype.card I) (F i) := by
  by_contra! possible
  unfold Incompatible at possible
  push Not at possible
  choose v u own centre small using possible
  have over := separated_windows quiet rich same native cross size sub sz cap budget few wide own centre
  have sum := sum_le_sum (s := univ) (fun i _ => small i)
  rw [← mul_sum,sum_const,card_univ,smul_eq_mul,mul_comm 4,mul_assoc] at sum
  have pos : 0 < Fintype.card I := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (live line (fun z => ∑ i, H i z)).card by omega)
    obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.mp hx).2
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  exact over.not_ge ((Nat.mul_le_mul_left 4 (sum_live_le (fun i => v i - u i))).trans
    (Nat.le_of_mul_le_mul_left sum pos))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
