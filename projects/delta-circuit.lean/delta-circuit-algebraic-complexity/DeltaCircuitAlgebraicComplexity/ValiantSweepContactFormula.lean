import DeltaCircuitAlgebraicComplexity.ValiantSweepPackedFormula
import DeltaCircuitAlgebraicComplexity.ValiantSweepNetContact

/-! Fix the actual subtotals and a single high-contact component before
selecting any sparse family. All the missed groups lie in that component. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live EdgeProbe
open scoped Classical

variable {J R W K : Type} [Field K] [Fintype W] [Fintype J] [Fintype R]
  {d m n b L s p h t : ℕ} {f : J → Ports W d → K} {l : J → J} {a y : W}

theorem local_misses (ok : Routed f m n l) (cap : Fintype.card J*n ≤ b)
    {S : Finset ↥(occupied l)} (hard : ¬ LocalCover (original f l) S m b L)
    (cuts : R → Cut) (large : ∀ k, Route d m (cuts k))
    (slack : ∀ i, (active d cuts i).card + s ≤ L) :
    s < (S.filter fun i => ∀ k, Unfillable (original f l i) (cuts k) b).card := by
  let T := S.filter fun i => ∀ k, Unfillable (original f l i) (cuts k) b
  by_contra! small
  choose extra route under using fun i : ↥T => route_used ok i.val
  have sparse (i : ℕ) : (active d (Sum.elim cuts extra) i).card ≤ L := by
    apply (active_append d cuts extra i).trans
    rw [Fintype.card_coe]
    exact (Nat.add_le_add_left small _).trans (slack i)
  refine hard ⟨R ⊕ ↥T,inferInstance,Sum.elim cuts extra,?_,sparse,?_⟩
  · rintro (k | i)
    · exact large k
    · exact route i
  intro j hj
  by_cases hit : ∃ k, ¬ Unfillable (original f l j) (cuts k) b
  · obtain ⟨k,low⟩ := hit
    exact ⟨.inl k,low⟩
  push Not at hit
  let i : ↥T := ⟨j,mem_filter.mpr ⟨hj,hit⟩⟩
  obtain ⟨H,cost,same⟩ := off_pick (under i)
  have le := (Nat.mul_le_mul_right n (card_le_univ (routeFiber l j.val))).trans cap
  exact ⟨.inr i,off_read (read_raise cost le) same⟩

def ContactLaw (g : J → Ports W d → K) (m b L : ℕ) : Prop :=
  let N := Fintype.card W^d
  (∀ (I : Type) [Fintype I] [DecidableEq I] (tag : J → I),
    (∀ k, LocalCover g (univ.filter fun i => tag i = k) m b L) →
    ∃ i j, tag i ≠ tag j ∧ N < (netContact g tag i j).card) ∧
  ∃ i, let S := cluster g N i
       L < S.card ∧ (∀ j ∈ S, ∀ E : Finset (Ports W d), E.card ≤ N → Reach g E i j) ∧
       ∀ (R : Type) [Fintype R] (cuts : R → Cut) (s : ℕ), (∀ k, Route d m (cuts k)) →
         (∀ k, (active d cuts k).card + s ≤ L) →
           s < (S.filter fun j => ∀ k, Unfillable (g j) (cuts k) b).card

theorem contact_law
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (hd : mergeWidth p L ≤ d)
    (pos : 1 ≤ L) (wide : 13 ≤ Fintype.card W) (room : 2^L ≤ Fintype.card W)
    (few : Fintype.card J ≤ Fintype.card W ^ p) (cap : Fintype.card J*n ≤ Fintype.card W ^ p) :
    ContactLaw (original f l) (mergeWidth p L) (Fintype.card W^p) L := by
  obtain ⟨i,hard⟩ := hard_cluster eq ok hd pos wide room few cap
  refine ⟨fun I _ _ => net_pair eq ok hd pos wide room few cap,i,?_,?_,
    fun R _ cuts s => local_misses (s := s) ok cap hard cuts⟩
  · have le := local_misses ok cap hard (fun k : Empty => k.elim)
      (fun k => k.elim) (s := L) (fun _ => by simp [active])
    exact le.trans_le (card_filter_le _ _)
  · intro j hj E small
    exact walk_survives (mem_filter.mp hj).2 small

def ContactTable (K : Type) [Field K] (d p h L t : ℕ) (a y : W) : Prop :=
  let w := Fintype.card W
  let m := mergeWidth (p+h) L
  ∃ (g : Atom d t → Ports W d → K) (u : Atom d t → Atom d t), Pure g ∧
    (∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, g i z) ∧
    Routed g m (w^h) u ∧ Exclusive g m (w^h) u ∧
    (∀ i, ∃ z, Off z ∧ original g u i z ≠ 0) ∧
    (∀ c, Route d m c → RotationLaw (original g u) c (p+h) L) ∧
    SharedRoutes g u (p+h) L (w^h) ∧ ContactLaw (original g u) m (w^(p+h)) L

theorem packed_contact (table : PackedTable K d p h L t a y)
    (wide : 13 ≤ Fintype.card W) (room : 2^L ≤ Fintype.card W)
    (few : allowance d t ≤ Fintype.card W ^ p) (pos : 1 ≤ L) (hd : mergeWidth (p+h) L ≤ d) :
    ContactTable K d p h L t a y := by
  obtain ⟨g,u,pure,eq,ok,ex,nonzero,rotation,_,shared,_⟩ := table
  have cnt := (atom_count d t).trans few
  have more := cnt.trans (Nat.pow_le_pow_right (by omega : 0 < Fintype.card W) (Nat.le_add_right p h))
  have cap := Nat.mul_le_mul_right (Fintype.card W^h) cnt
  rw [← pow_add] at cap
  exact ⟨g,u,pure,eq,ok,ex,nonzero,rotation,shared,contact_law eq ok hd pos wide room more cap⟩

theorem collapse_contact (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ L h d W : ℕ, let p := 8*k+1; let m := mergeWidth (p+h) L
      1 ≤ L → m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W+12 < w ∧ 2^L ≤ w ∧ allowance d t < w^p ∧
          ∀ a y : Fin w, ContactTable K d p h L t a y := by
  obtain ⟨k,all⟩ := collapse_packed small
  refine ⟨k,fun L h d W pos hd long => ?_⟩
  obtain ⟨w,t,wide,room,few,table⟩ := all L h d W pos hd long
  refine ⟨w,t,wide,room,few,fun a y => ?_⟩
  apply packed_contact (table a y) _ _ _ pos hd
  · rw [Fintype.card_fin]; omega
  · rw [Fintype.card_fin]; exact room
  · rw [Fintype.card_fin]; exact few.le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
