import DeltaCircuitAlgebraicComplexity.ValiantSweepPortResidual
import DeltaCircuitAlgebraicComplexity.ValiantSweepErrorLaw

/-! Even after reserving two additional copies of the state alphabet,
the original completion errors are too few to erase half the remaining
legal paths. No new routing or new completion is chosen. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W X K J : Type} [Field K] [Fintype W] [Fintype X] [Fintype J]
  {d p L n w G t r b : ℕ} {f : J → Ports W d → K} {l : J → J} {a y : W}

theorem port_loss (hd : mergeWidth p L ≤ d) (pos : 1 ≤ L)
    (wide : 13+4*4^d ≤ w) (ratio : w ≤ 4*t) (few : G ≤ w^p) (cap : G*n ≤ w^p) :
    2*(G * 2 * twoCost (G*n) (w^p) * w^(d-mergeWidth p L)) < t^d := by
  have wp : 0 < w := by omega
  have big : p ≤ groupExponent p p L := by
    have le := Nat.mul_le_mul_left (p+p) pos
    rw [mul_one] at le
    unfold groupExponent
    omega
  have loss : 4^d * (2*(G * 2 * twoCost (G*n) (w^p))) < w ^ mergeWidth p L := by
    calc
      _ = G * twoCost (G*n) (w^p) * (4*4^d) := by ring
      _ ≤ G * (w^p + twoCost (w^p) (w^p)) * w :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ ((twoCost_mono cap le_rfl).trans
          (Nat.le_add_left _ _))) (by omega)
      _ < w^(p*5+p*2+1) * w := Nat.mul_lt_mul_of_pos_right (common_gap (by omega) few p) wp
      _ ≤ _ := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right wp (by unfold mergeWidth; omega)
  have h := Nat.mul_lt_mul_of_pos_right loss (pow_pos wp (d-mergeWidth p L))
  rw [← pow_add,Nat.add_sub_of_le hd,mul_assoc (4^d),mul_assoc 2] at h
  apply Nat.lt_of_mul_lt_mul_left (a := 4^d)
  rw [← mul_pow]
  exact h.trans_le (Nat.pow_le_pow_left ratio _)

theorem port_live (C : PortCode X W) {F : Ports W d → K}
    (quiet : ∀ z, Off z → F z = 0)
    (lower : Fintype.card W^d ≤ (live line F).card + b) :
    Fintype.card X^d ≤ (live line (contrast C F)).card + b := by
  let src := (univ : Finset (PathWord W d)) \ live line F
  let tgt := (univ : Finset (PathWord X d)) \ live line (contrast C F)
  have le : tgt.card ≤ src.card := by
    apply card_le_card_of_injOn (fun x i => C.plain (x i))
    · intro x hx
      have miss := (mem_sdiff.mp hx).2
      refine mem_sdiff.mpr ⟨mem_univ _,fun h => miss ?_⟩
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [code_target C quiet]
      exact (mem_filter.mp h).2
    · intro x _ y _ h
      exact funext fun i => C.plain.injective (congrFun h i)
  simp only [src,tgt,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fun,
    Fintype.card_fin] at le
  omega

theorem coded_support (C : PortCode X W)
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (hd : mergeWidth p L ≤ d)
    (pos : 1 ≤ L) (wide : 13+4*4^d ≤ Fintype.card W) (ratio : Fintype.card W ≤ 4*Fintype.card X)
    (few : Fintype.card J ≤ Fintype.card W^p) (cap : Fintype.card J*n ≤ Fintype.card W^p)
    (dir : ↥(occupied l) → Side) (large : ∀ j, Route d (mergeWidth p L) (dir j))
    (H : ↥(occupied l) → Ports W d → K) (low : ∀ i, Readable (dir i) (Fintype.card W^p) (H i))
    (same : ∀ i z, Off z → H i z = original f l i z) :
    Fintype.card X^d < 2*(live line (fun z => ∑ i, contrast C (H i) z)).card := by
  have quiet (z) (bad : Off z) : ∑ i, H i z = 0 := by
    rw [sum_congr rfl (fun j _ => same j z bad),fiber_sum,← eq,diagonal_input,ite_eq_right bad]
  have lower := port_live C quiet (routed_support eq ok cap dir large H low same)
  have loss := port_loss hd pos wide ratio few cap
  rw [show (fun z => ∑ i, contrast C (H i) z) = contrast C (fun z => ∑ i, H i z)
    from funext (code_total C H)]
  omega

theorem code_budget (large : 4^p ≤ t) (ratio : w ≤ 4*t) : w^p ≤ t^(p+1) := by
  calc
    _ ≤ (4*t)^p := Nat.pow_le_pow_left ratio _
    _ ≤ t^(p+1) := by rw [mul_pow,pow_succ,mul_comm (4^p)]; exact Nat.mul_le_mul_left _ large

theorem port_room (hp : 1 ≤ p) (r : ℕ) :
    2*errorWidth (p+1) r ≤ mergeWidth p (r+6) := by
  unfold errorWidth mergeWidth groupExponent
  rw [show r+6-1 = r+5 by omega]
  nlinarith [Nat.zero_le (p*r)]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
