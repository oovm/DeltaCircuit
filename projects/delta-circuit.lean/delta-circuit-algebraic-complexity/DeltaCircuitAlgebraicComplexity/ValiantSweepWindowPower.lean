import DeltaCircuitAlgebraicComplexity.ValiantSweepWindowLeak
import DeltaCircuitAlgebraicComplexity.ValiantDenseAddresses

/-! Choose the same group before deciding how any of its legal values
will be completed. Its surviving diagonal forces large local support. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W K J : Type} [Field K] [Fintype W] [Fintype J]
  {d k b m n G p L h : ℕ} {S : Finset (Fin d)} {F : Ports W d → K} {c : Side}
  {f : J → Ports W d → K} {l : J → J} {a y : W}

theorem window_power_of_rank (sub : S ⊆ across d c) (size : k ≤ S.card)
    (low : WindowLow S c b F) (pos : 0 < Fintype.card W) (hb : 0 < b)
    (many : Fintype.card W^d < 2*G*(live line F).card)
    (nearGap : 8*G*b*S.card.choose k ≤ Fintype.card W^k)
    (gap : 32*G^3*b*Fintype.card W^h ≤ Fintype.card W^S.card) :
    G * Fintype.card W^(d+h) < (windowHits F S k).card := by
  let w := Fintype.card W
  let R := w^(d-S.card)*b
  let B := S.card.choose k * w^(S.card-k)
  let D := (live line F).card
  let E := (windowHits F S k).card
  have sd : S.card ≤ d := by simpa using card_le_univ S
  have bound : 2*G*(4*R*B) ≤ w^d := by
    calc
      _ = 8*G*b*S.card.choose k * w^(S.card-k) * w^(d-S.card) := by unfold R B; ring
      _ ≤ w^k * w^(S.card-k) * w^(d-S.card) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ nearGap)
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le size,← pow_add,Nat.add_sub_of_le sd]
  have small : 4*R*B ≤ D := (Nat.lt_of_mul_lt_mul_left (bound.trans_lt many)).le
  have upper : D*D ≤ 8*R*E :=
    quadratic (Nat.mul_pos (pow_pos pos _) hb) small (window_leak_of_rank sub size low)
  have square : w^d*w^d < 32*G^2*R*E := by
    calc
      _ < (2*G*D)^2 := by rw [← sq]; exact Nat.pow_lt_pow_left many (by decide)
      _ = (2*G)^2*(D*D) := by ring
      _ ≤ (2*G)^2*(8*R*E) := Nat.mul_le_mul_left _ upper
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_left (a := 32*G^2*R)
  calc
    _ = w^d * (32*G^3*b*w^h * w^(d-S.card)) := by unfold R w; rw [pow_add]; ring
    _ ≤ w^d * (w^S.card * w^(d-S.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ gap)
    _ = w^d*w^d := by rw [← pow_add,Nat.add_sub_of_le sd]
    _ < _ := square

theorem window_power (sub : S ⊆ across d c) (size : k ≤ S.card)
    (low : Readable c b F) (pos : 0 < Fintype.card W) (hb : 0 < b)
    (many : Fintype.card W^d < 2*G*(live line F).card)
    (nearGap : 8*G*b*S.card.choose k ≤ Fintype.card W^k)
    (gap : 32*G^3*b*Fintype.card W^h ≤ Fintype.card W^S.card) :
    G * Fintype.card W^(d+h) < (windowHits F S k).card :=
  window_power_of_rank sub size (window_cost S low) pos hb many nearGap gap

theorem window_scale_of_rank (sub : S ⊆ across d c) (size : 4*p+1+h ≤ S.card)
    (low : WindowLow S c (Fintype.card W^p) F)
    (many : Fintype.card W^d < 2*G*(live line F).card) (few : G ≤ Fintype.card W^p)
    (wide : 32 + 8*2^d ≤ Fintype.card W) :
    G * Fintype.card W^(d+h) < (windowHits F S (2*p+1)).card := by
  let w := Fintype.card W
  have pos : 0 < w := by unfold w; omega
  apply window_power_of_rank sub (by omega) low pos (pow_pos pos _) many
  · have cnt : S.card.choose (2*p+1) ≤ 2^d := by
      rw [← card_powersetCard]
      have incl : S.powersetCard (2*p+1) ⊆ (univ : Finset (Fin d)).powerset :=
        fun T _ => mem_powerset.mpr (subset_univ _)
      simpa using card_le_card incl
    calc
      _ ≤ 8*w^p*w^p*2^d := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ few)) cnt
      _ = w^(2*p)*(8*2^d) := by rw [mul_comm 2 p,pow_mul]; ring
      _ ≤ w^(2*p)*w := Nat.mul_le_mul_left _ (by unfold w; omega)
      _ = _ := (pow_succ w _).symm
  · calc
      _ ≤ w*(w^p)^3*w^p*w^h := by
        have big : 32 ≤ w := by unfold w; omega
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul big
          (Nat.pow_le_pow_left few _)))
      _ = w^(4*p+1+h) := by rw [pow_add,pow_succ w (4*p),mul_comm 4 p,pow_mul]; ring
      _ ≤ _ := Nat.pow_le_pow_right pos size

theorem window_scale (sub : S ⊆ across d c) (size : 4*p+1+h ≤ S.card)
    (low : Readable c (Fintype.card W^p) F)
    (many : Fintype.card W^d < 2*G*(live line F).card) (few : G ≤ Fintype.card W^p)
    (wide : 32 + 8*2^d ≤ Fintype.card W) :
    G * Fintype.card W^(d+h) < (windowHits F S (2*p+1)).card :=
  window_scale_of_rank sub size (window_cost S low) many few wide

theorem persistent_diagonal
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (hd : mergeWidth p L ≤ d)
    (pos : 1 ≤ L) (wide : 13 ≤ Fintype.card W)
    (few : Fintype.card J ≤ Fintype.card W ^ p) (cap : Fintype.card J*n ≤ Fintype.card W ^ p) :
    ∃ i, ∀ c, Route d (mergeWidth p L) c → ∀ H, Readable c (Fintype.card W^p) H →
      (∀ z, Off z → H z = original f l i z) →
      Fintype.card W^d < 2*Fintype.card J*(live line H).card := by
  by_contra! bad
  choose cuts large H cost same small using bad
  have lower := routed_support eq ok cap cuts large H cost same
  have loss := Nat.mul_lt_mul_of_pos_right (packed_loss pos wide few cap)
    (pow_pos (by omega : 0 < Fintype.card W) (d-mergeWidth p L))
  rw [← pow_add,Nat.add_sub_of_le hd,mul_assoc 2] at loss
  have sub : live line (fun z => ∑ i, H i z) ⊆ univ.biUnion (fun i => live line (H i)) := by
    intro x hx
    obtain ⟨i,hi,nz⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,nz⟩⟩
  have union := (card_le_card sub).trans card_biUnion_le
  have total := sum_le_sum (s := univ) fun i _ => small i
  rw [← mul_sum,sum_const,card_univ,smul_eq_mul] at total
  have upper := (Nat.mul_le_mul_left (2*Fintype.card J) union).trans
    (total.trans (Nat.mul_le_mul_right _ (occupied_le l)))
  rw [mul_comm 2,mul_assoc] at upper
  have rich : Fintype.card W^d < 2 * (live line (fun z => ∑ i, H i z)).card := by omega
  have nonempty : 0 < Fintype.card J := by
    by_contra! empty
    have le := occupied_le l
    have zero : Fintype.card ↥(occupied l) = 0 := by omega
    let _ := Fintype.card_eq_zero_iff.mp zero
    simp [live] at rich
  exact (Nat.mul_lt_mul_of_pos_left rich nonempty).not_ge upper

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
