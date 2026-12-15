import DeltaCircuitAlgebraicComplexity.ValiantSweepMergeCount

/-! First fix a grouping, then choose the test direction. Every node of
the subsequent tree may take a different completion of the chosen group. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live ChoiceTree
open scoped Classical

variable {J Q K : Type} [Fintype J] [Field K] [Fintype Q] {d m n p L w G H : ℕ}
  {f : J → Ports Q d → K} {l : J → J} {c : Side} {a b : Q}

def mergeWidth (p L : ℕ) := p*5 + groupExponent p p L*2 + 1 + 1

theorem merge_gap (wide : 13 ≤ w) (few : G ≤ w^p) (cap : G*n ≤ w^p) (H : ℕ) :
    G * (w^H + 2*twoCost (G*n) (w^H)) < w^(p*5 + H*2 + 1 + 1) := by
  have le := twoCost_mono cap (le_refl (w^H))
  calc
    _ ≤ G * (w^H + twoCost (w^p) (w^H)) * 2 := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    _ < w^(p*5+H*2+1) * 2 := Nat.mul_lt_mul_of_pos_right (common_gap wide few H) (by decide)
    _ ≤ _ := by rw [pow_succ _ (p*5+H*2+1)]; exact Nat.mul_le_mul_left _ (by omega)

def CheapAt (f : J → Ports Q d → K) (l : J → J) (n : ℕ) (i : ↥(occupied l)) (c : Side) :=
  ¬ Unfillable (original f l i) c ((routeFiber l i.val).card*n)

theorem route_used (ok : Routed f m n l) (i : ↥(occupied l)) :
    ∃ c, Route d m c ∧ CheapAt f l n i c := by
  obtain ⟨c,u,route,cost,same,_⟩ := ok i.val i.property
  exact ⟨c,route,off_read cost same⟩

def RouteTest (f : J → Ports Q d → K) (l : J → J) (p L : ℕ) (c : Side) :=
  let w := Fintype.card Q
  ∃ j : ↥(occupied l), Unfillable (original f l j) c (w ^ groupExponent p p L) ∧
    ∀ T : ChoiceTree, T.leaves ≤ L →
      accepts (fun e => ¬ Unfillable (original f l j) e (w^p)) T →
      ∃ k : ↥(occupied l), k ≠ j ∧ ∀ v, directions c T v → Unfillable (original f l k) v (w^p)

theorem all_routes
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, f i z)
    (one : ∀ i, ∃ e, Route d (mergeWidth p L) e ∧ Readable e n (f i))
    (wide : 13 ≤ Fintype.card Q) (pos : 1 ≤ L) (hd : mergeWidth p L ≤ d)
    (few : Fintype.card J ≤ Fintype.card Q ^ p)
    (cap : Fintype.card J*n ≤ Fintype.card Q ^ p) :
    ∃ l : J → J, Routed f (mergeWidth p L) n l ∧ Exclusive f (mergeWidth p L) n l ∧
      ∀ c, Route d (mergeWidth p L) c → RouteTest f l p L c := by
  obtain ⟨u,hu,ex⟩ := minimal_routing a one
  refine ⟨u,hu,ex,fun v route => ?_⟩
  have big : p ≤ groupExponent p p L := by
    have le := Nat.mul_le_mul_left (p+p) pos
    rw [mul_one] at le
    unfold groupExponent
    omega
  have lim := cap.trans (Nat.pow_le_pow_right (by omega : 0 < Fintype.card Q) big)
  obtain ⟨j,hard⟩ := routed_hard eq hu route hd lim (merge_gap wide few cap _)
  refine ⟨j,hard,fun T size ok => ?_⟩
  have quiet (z) (bad : Off z) : ∑ i, original f u i z = 0 := by
    rw [fiber_sum,← eq,diagonal_input,ite_eq_right bad]
  have le := group_power wide ((occupied_le u).trans few) p T size
  exact off_partner (n := Fintype.card Q ^ p) (j := j) a quiet ok
    (fun g off r cost => le.trans_lt (hard g off r cost))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
