import DeltaCircuitAlgebraicComplexity.ValiantSweepRetainedDensity
import DeltaCircuitAlgebraicComplexity.ValiantSweepMergeTree

/-! Covering the original subtotals by sparse directions is impossible
even with independent completions. Compare every change with the original
path values before applying the density inequality. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live EdgeProbe
open scoped Classical

variable {J R W K : Type} [Field K] [Fintype W] [Fintype J] [Fintype R]
  {d n m q b : ℕ} {f : J → Ports W d → K} {l : J → J} {a y : W}

theorem routed_support
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f m n l) (big : Fintype.card J * n ≤ b)
    (dir : ↥(occupied l) → Side) (wide : ∀ i, Route d m (dir i))
    (H : ↥(occupied l) → Ports W d → K) (cost : ∀ i, Readable (dir i) b (H i))
    (same : ∀ i z, Off z → H i z = original f l i z) :
    Fintype.card W ^ d ≤ (live line (fun z => ∑ i, H i z)).card +
      Fintype.card J * 2 * twoCost (Fintype.card J*n) b * Fintype.card W ^ (d-m) := by
  let A := fun i => changed (original f l i) (H i)
  have cover : (univ : Finset (PathWord W d)) ⊆ live line (fun z => ∑ i, H i z) ∪ univ.biUnion A := by
    intro x _
    by_cases hit : ∃ i, original f l i (line x) ≠ H i (line x)
    · obtain ⟨i,hi⟩ := hit
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
    push Not at hit
    apply mem_union_left
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (∑ i, H i (line x)) ≠ 0
    rw [← sum_congr rfl (fun i _ => hit i),fiber_sum,← eq,diagonal_input,
      ite_eq_left (show (line x).1 = (line x).2 from rfl)]
    exact one_ne_zero
  have many := (card_biUnion_le (s := univ) (t := A)).trans
    (sum_le_sum fun i _ => charged_changes a ok (wide i) i (same i) (cost i) big)
  rw [← sum_mul,← sum_mul,fiber_card,← mul_assoc] at many
  have bound := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left many _))
  rw [card_univ,Fintype.card_fun,Fintype.card_fin] at bound
  exact bound

theorem simultaneous_retained {v : ℕ} (S : Finset ℕ)
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f m n l) (hd : m ≤ d) (big : Fintype.card J * n ≤ b)
    (cuts : R → Cut) (wide : ∀ k, Route d m (cuts k))
    (pos : 0 < q) (room : ∀ i ∈ S, q ^ (active d cuts i).card ≤ Fintype.card W)
    (large : ∀ k, v ≤ (retained d S (cuts k)).card)
    (gap : 2 * (Fintype.card J * b) < q^v)
    (loss : 2 * (Fintype.card J * 2 * twoCost (Fintype.card J*n) b) < Fintype.card W ^ m) :
    ∃ i, ∀ k, Unfillable (original f l i) (cuts k) b := by
  by_contra! cheap
  choose k low using cheap
  choose H cost same using fun i => off_pick (low i)
  have off (z) (bad : Off z) : ∑ i, H i z = 0 := by
    rw [sum_congr rfl (fun i _ => same i z bad),fiber_sum,← eq,diagonal_input,ite_eq_right bad]
  have density := retained_density (f := H) (r := fun _ => b) a pos cuts S room
    large (fun i => ⟨k i,cost i⟩) off
  rw [sum_const,card_univ,smul_eq_mul] at density
  have bound := routed_support eq ok big (cuts ∘ k) (fun i => wide _) H cost same
  let _ : Nonempty W := ⟨a⟩
  have wp : 0 < Fintype.card W := Fintype.card_pos
  have missing := Nat.mul_lt_mul_of_pos_right loss (pow_pos wp (d-m))
  rw [← pow_add,Nat.add_sub_of_le hd,mul_assoc 2] at missing
  have half : Fintype.card W ^ d < 2 * (live line (fun z => ∑ i, H i z)).card := by omega
  have fewer := Nat.mul_le_mul_left (Fintype.card W ^ d) (Nat.mul_le_mul_right b (occupied_le l))
  have upper := Nat.mul_le_mul_left 2 (density.trans fewer)
  have lower := Nat.mul_lt_mul_of_pos_left gap (pow_pos wp d)
  have strict := Nat.mul_lt_mul_of_pos_left half (pow_pos pos v)
  rw [mul_left_comm 2 (Fintype.card W ^ d)] at upper
  rw [mul_left_comm (q^v),mul_comm (q^v) (Fintype.card W ^ d)] at strict
  exact (lower.trans strict).not_ge upper

theorem simultaneous_unfillable
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f m n l) (hd : m ≤ d) (big : Fintype.card J * n ≤ b)
    (cuts : R → Cut) (wide : ∀ k, Route d m (cuts k))
    (pos : 0 < q) (room : ∀ i, q ^ (active d cuts i).card ≤ Fintype.card W)
    (gap : 2 * (Fintype.card J * b) < q^m)
    (loss : 2 * (Fintype.card J * 2 * twoCost (Fintype.card J*n) b) < Fintype.card W ^ m) :
    ∃ i, ∀ k, Unfillable (original f l i) (cuts k) b := by
  apply simultaneous_retained (range d) eq ok hd big cuts wide pos (fun i _ => room i) _ gap loss
  intro k
  rw [retained,inter_eq_left.mpr (show boundary (cuts k) d ⊆ range d from filter_subset _ _)]
  exact (wide k).2

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
