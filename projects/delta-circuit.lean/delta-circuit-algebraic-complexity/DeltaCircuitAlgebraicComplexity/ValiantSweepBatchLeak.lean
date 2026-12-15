import DeltaCircuitAlgebraicComplexity.ValiantSweepPackedLeak
import DeltaCircuitAlgebraicComplexity.ValiantSweepPackedScale
import DeltaCircuitAlgebraicComplexity.ValiantSweepFrequent

/-! A batch can choose its own sparse menu, independently of all other
batches. Charge only wrong entries surviving its internal cancellations. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live EdgeProbe
open scoped Classical

variable {J I R W K : Type} [Field K] [Fintype W] [Fintype J] [Fintype I] [Fintype R]
  {d q m b t n L : ℕ} {f : J → Ports W d → K} {l : J → J}

def batchSize (l : J → J) (S : Finset ↥(occupied l)) :=
  ∑ i ∈ S, (routeFiber l i.val).card

theorem batch_card (l : J → J) (S : Finset ↥(occupied l)) : S.card ≤ batchSize l S := by
  simpa only [batchSize,sum_const,smul_eq_mul,mul_one] using
    (sum_le_sum (s := S) (f := fun _ => 1) (g := fun i => (routeFiber l i.val).card)
      fun i _ => card_pos.mpr (routeFiber_nonempty i.property))

theorem subtotal_live [DecidableEq I] (tag : J → I) (f : J → Ports W d → K) :
    (live line (fun z => ∑ i, f i z)).card ≤
      ∑ k, (live line (subtotal f (univ.filter fun i => tag i = k))).card := by
  apply le_trans _ card_biUnion_le
  apply card_le_card
  intro x hx
  have nz := (mem_filter.mp hx).2
  change (∑ i, f i (line x)) ≠ 0 at nz
  rw [← sum_fiberwise univ tag (fun i => f i (line x))] at nz
  obtain ⟨k,hk,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨mem_univ _,hit⟩⟩

theorem batch_leak (a : W) (ok : Routed f m n l) (big : Fintype.card J * n ≤ b)
    (S : Finset ↥(occupied l)) (pos : 0 < q) (cuts : R → Cut)
    (wide : ∀ k, Route d m (cuts k))
    (room : ∀ i, q ^ (active d cuts i).card ≤ Fintype.card W)
    (low : ∀ i ∈ S, ∃ k, ¬ Unfillable (original f l i) (cuts k) b) (t : ℕ) :
    let N := Fintype.card W ^ d
    let A := batchSize l S
    let D := (live line (subtotal (original f l) S)).card
    let E := (wrongEntries (subtotal (original f l) S)).card
    let loss := 2 * twoCost (Fintype.card J*n) b * Fintype.card W ^ (d-m)
    q^m * D * (t+1) ≤ A * (N * b * (1+t) * (t+1) + q^m * loss * (t+1)) + q^m * E := by
  intro N A D E loss
  choose k under using fun i : ↥S => low i.val i.property
  choose H cost same using fun i => off_pick (under i)
  let F := subtotal (original f l) S
  let G := fun z => ∑ i, H i z
  have original_sum (z) : F z = ∑ i : ↥S, original f l i.val z :=
    (sum_coe_sort S (fun i => original f l i z)).symm
  have agree (z) (off : Off z) : G z = F z := by
    rw [original_sum]
    exact sum_congr rfl fun i _ => same i z off
  have residual : wrongEntries G = wrongEntries F := by
    ext z
    by_cases bad : Off z
    · simp [wrongEntries,bad,agree z bad]
    · simp [wrongEntries,bad]
  let C := fun i : ↥S => changed (original f l i.val) (H i)
  have union : live line F ⊆ live line G ∪ univ.biUnion C := by
    intro x hx
    by_cases hit : ∃ i, original f l (Subtype.val (i : ↥S)) (line x) ≠ H i (line x)
    · obtain ⟨i,hi⟩ := hit
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
    push Not at hit
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have nz := (mem_filter.mp hx).2
    rw [original_sum,sum_congr rfl (fun i _ => hit i)] at nz
    exact nz
  have count : (univ.biUnion C).card ≤ A * loss := by
    have each (i : ↥S) : (C i).card ≤ (routeFiber l i.val.val).card * loss := by
      apply (charged_changes a ok (wide (k i)) i.val (same i) (cost i) big).trans
      unfold loss
      exact le_of_eq (by ring)
    have all := card_biUnion_le.trans (sum_le_sum (s := univ) fun i _ => each i)
    rw [← sum_mul,sum_coe_sort S (fun i => (routeFiber l i.val).card)] at all
    exact all
  have paths : D ≤ (live line G).card + A * loss :=
    (card_le_card union).trans ((card_union_le _ _).trans (Nat.add_le_add_left count _))
  have bound := sparse_leak (f := H) (r := fun _ => b) a pos cuts room (fun k => (wide k).2)
    (fun i => ⟨k i,cost i⟩) t
  change q^m * (live line G).card * (t+1) ≤
    N * (∑ _ : ↥S, b) * (1+t) * (t+1) + q^m * (wrongEntries G).card at bound
  rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul,residual] at bound
  have sz : S.card ≤ A := batch_card l S
  calc
    _ ≤ q^m * ((live line G).card + A * loss) * (t+1) := by gcongr
    _ = q^m * (live line G).card * (t+1) + q^m * (A*loss) * (t+1) := by ring
    _ ≤ N * (S.card*b) * (1+t) * (t+1) + q^m * E + q^m * (A*loss) * (t+1) :=
      Nat.add_le_add_right bound _
    _ ≤ N * (A*b) * (1+t) * (t+1) + q^m * E + q^m * (A*loss) * (t+1) := by gcongr
    _ = _ := by ring

def Menu (f : J → Ports W d → K) (S : Finset J) (m b q : ℕ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (cuts : R → Cut), (∀ k, Route d m (cuts k)) ∧
    (∀ i, q ^ (active d cuts i).card ≤ Fintype.card W) ∧
    ∀ i ∈ S, ∃ k, ¬ Unfillable (f i) (cuts k) b

theorem partition_leak [DecidableEq I] {a y : W}
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f m n l) (big : Fintype.card J * n ≤ b) (pos : 0 < q)
    (tag : ↥(occupied l) → I)
    (low : ∀ k, Menu (original f l) (univ.filter fun i => tag i = k) m b q) (t : ℕ) :
    let N := Fintype.card W ^ d
    let loss := 2 * twoCost (Fintype.card J*n) b * Fintype.card W ^ (d-m)
    let E := ∑ k, (wrongEntries (subtotal (original f l) (univ.filter fun i => tag i = k))).card
    q^m * N * (t+1) ≤ Fintype.card J * (N * b * (1+t) * (t+1) + q^m * loss * (t+1)) + q^m * E := by
  intro N loss E
  let S := fun k => univ.filter fun i => tag i = k
  let D := fun k => (live line (subtotal (original f l) (S k))).card
  have full : live line (fun z => ∑ i, original f l i z) = univ := by
    ext x
    simp only [live,mem_filter,mem_univ,true_and,fiber_sum,← eq,diagonal_input,
      ite_eq_left (show (line x).1 = (line x).2 from rfl)]
    exact iff_true_intro one_ne_zero
  have lower : N ≤ ∑ k, D k := by
    have le := subtotal_live tag (original f l)
    rw [full,card_univ,Fintype.card_fun,Fintype.card_fin] at le
    exact le
  have count : ∑ k, batchSize l (S k) = Fintype.card J := by
    unfold batchSize S
    rw [sum_fiberwise,fiber_card]
  have each (k) : q^m * D k * (t+1) ≤
      batchSize l (S k) * (N * b * (1+t) * (t+1) + q^m * loss * (t+1)) +
        q^m * (wrongEntries (subtotal (original f l) (S k))).card := by
    obtain ⟨R,iR,cuts,wide,room,cheap⟩ := low k
    exact batch_leak a ok big (S k) pos cuts wide room cheap t
  have all := sum_le_sum (s := univ) fun k _ => each k
  rw [← sum_mul,← mul_sum,sum_add_distrib,← sum_mul,count,← mul_sum] at all
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lower)).trans all

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
