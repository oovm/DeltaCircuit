import DeltaCircuitAlgebraicComplexity.ValiantSweepPortSupport

/-! Use the original routing, then take all port differences of the
net value of each prescribed batch. The batch incompatible with the
centre is also hard modulo all sums of terms missing a port. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W X J I K : Type} [Field K] [Fintype W] [Fintype X] [Fintype J] [Fintype I]
  {d p n L r m b : ℕ} {f : J → Ports W d → K} {l : J → J} {a y : W}
  {c : Side} {A : I → Finset (Fin d)} {F : I → Ports W d → K}

def PortLaw (C : PortCode X W) (g : J → Ports W d → K) (m p : ℕ) : Prop :=
  let w := Fintype.card W
  let t := Fintype.card X
  ∀ (dir : J → Side), (∀ j, Route d m (dir j)) →
    (∀ j, ¬ Unfillable (g j) (dir j) (w^p)) →
    ∀ (I : Type) [Fintype I] [DecidableEq I] (tag : J → I), Fintype.card I ≤ w^p →
    ∀ (c : Side) (A : I → Finset (Fin d)) (r : ℕ), (∀ j, Aligned (A (tag j)) c (dir j)) →
    (∀ i, A i ⊆ across d c) → (∀ i, errorWidth (p+1) r ≤ (A i).card) →
    CentreTest (fun i => contrast C (batchTable g tag i)) A c (t^(2*(p+1))) (3*(p+1)+1) r

theorem coded_centre (C : PortCode X W)
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (hd : mergeWidth p L ≤ d)
    (pos : 1 ≤ L) (wide : 13+4*4^d ≤ Fintype.card W) (ratio : Fintype.card W ≤ 4*Fintype.card X)
    (room : 4^p ≤ Fintype.card X) (base : 32+8*2^d ≤ Fintype.card X)
    (few : Fintype.card J ≤ Fintype.card W^p) (cap : Fintype.card J*n ≤ Fintype.card W^p) :
    PortLaw C (original f l) (mergeWidth p L) p := by
  intro dir large paid I _ _ tag count c A r align cross sz
  choose H cost same using fun j => off_pick (paid j)
  let t := Fintype.card X
  let V := fun j => contrast C (H j)
  let B := fun i => contrast C (batchTable (original f l) tag i)
  have raised := code_budget room ratio
  have cnt := count.trans raised
  have agree (i z) (bad : Off z) : batchTable V tag i z = B i z := by
    unfold B batchTable contrast
    rw [portDelta_sum]
    exact sum_congr rfl (fun j _ => code_agree C (same j) z bad)
  have all (z) : ∑ i, batchTable V tag i z = ∑ j, V j z :=
    sum_fiberwise univ tag (fun j => V j z)
  have rich : t^d < 2*(live line (fun z => ∑ i, batchTable V tag i z)).card := by
    simp only [all]
    exact coded_support C eq ok hd pos wide ratio few cap dir large H cost same
  have zero (z) (bad : Off z) : ∑ i, B i z = 0 := by
    have quiet (x) (hx : Off x) : ∑ j, H j x = 0 := by
      rw [sum_congr rfl (fun j _ => same j x hx),fiber_sum,← eq,diagonal_input,ite_eq_right hx]
    have off : Off (plainPorts C z) := by
      intro h
      exact bad (funext fun i => C.plain.injective (congrFun h i))
    rw [← sum_congr rfl (fun i _ => agree i z bad),all]
    exact (code_total C H z).trans ((code_target C quiet z).trans (quiet _ off))
  have native (i) : WindowLow (A i) c (t^(2*(p+1))) (batchTable V tag i) := by
    let R := univ.filter fun j => tag j = i
    have one (j) (hj : j ∈ R) : WindowLow (A i) c (t^(p+1)) (V j) := by
      have al := align j
      rw [(mem_filter.mp hj).2] at al
      exact aligned_low al (read_raise (code_read C (cost j)) raised)
    obtain ⟨u,le,h⟩ := WindowLow.sum R one
    have lim : R.card*t^(p+1) ≤ t^(2*(p+1)) := by
      rw [two_mul,pow_add t (p+1) (p+1)]
      exact Nat.mul_le_mul_right _ ((card_le_univ R).trans ((occupied_le l).trans (few.trans raised)))
    exact ⟨u,le.trans (Nat.mul_le_mul_left _ lim),h⟩
  refine ⟨fun i => ⟨_,fits_self (native i) (agree i)⟩,?_⟩
  intro e S sub size
  have lim := batch_scale (by omega : 3 ≤ Fintype.card X) cnt
  exact fixed_disagreement zero rich agree native cross sz sub size (by omega) (by omega)
    (centre_limit (by omega) cnt) base

omit [Fintype W] in
theorem coded_opponent {C : PortCode X W}
    (law : CentreTest (fun i => contrast C (F i)) A c b p r)
    (s : I) (sub : A s ⊆ across d c) (sz : 4*p+2+r ≤ (A s).card) :
    ∃ i, i ≠ s ∧ Incompatible (A i) (A s) c c b p r (Fintype.card I) (contrast C (F i)) ∧
      PortResidual C (A i) (A s) c b p r (F i) := by
  obtain ⟨i,ne,hard⟩ := centre_opponent law s sub sz
  exact ⟨i,ne,hard,residual_port_test C hard⟩

omit [Fintype W] in
theorem coded_pair {C : PortCode X W}
    (law : CentreTest (fun i => contrast C (F i)) A c b p r)
    (cross : ∀ i, A i ⊆ across d c) (sz : ∀ i, 4*p+2+r ≤ (A i).card) (s : I) :
    ∃ i j, i ≠ s ∧ j ≠ i ∧ PortResidual C (A i) (A s) c b p r (F i) ∧
      PortResidual C (A j) (A i) c b p r (F j) := by
  obtain ⟨i,ne,_,first⟩ := coded_opponent law s (cross s) (sz s)
  obtain ⟨j,other,_,second⟩ := coded_opponent law i (cross i) (sz i)
  exact ⟨i,j,ne,other,first,second⟩

def PortSingles (C : PortCode X W) (g : J → Ports W d → K) (p r : ℕ) : Prop :=
  let t := Fintype.card X
  let b := t^(2*(p+1))
  let h := 3*(p+1)+1
  ∃ B : J → Finset (Fin d), (∀ i, (B i).card = errorWidth (p+1) r) ∧
    CentreTest (fun i => contrast C (g i)) B zigzag b h r ∧
    ∀ s : J, ∃ i, i ≠ s ∧
      Incompatible (B i) (B s) zigzag zigzag b h r (Fintype.card J) (contrast C (g i)) ∧
      PortResidual C (B i) (B s) zigzag b h r (g i)

theorem coded_singles {C : PortCode X W} (law : PortLaw C (original f l) m p)
    (ok : Routed f m n l) (room : 2*errorWidth (p+1) r ≤ m)
    (few : Fintype.card J ≤ Fintype.card W^p) (cap : Fintype.card J*n ≤ Fintype.card W^p) :
    PortSingles C (original f l) p r := by
  choose dir large under using route_used ok
  have paid (i) : ¬ Unfillable (original f l i) (dir i) (Fintype.card W^p) := by
    obtain ⟨H,cost,same⟩ := off_pick (under i)
    have le := (Nat.mul_le_mul_right n (card_le_univ (routeFiber l i.val))).trans cap
    exact off_read (read_raise cost le) same
  have make (i) : ∃ S ⊆ across d (dir i), S.card = errorWidth (p+1) r ∧
      Aligned S zigzag (dir i) := by
    apply aligned_half zigzag (dir i) _ _ (Subset.refl _)
    · rw [across_card]
      exact room.trans (large i).2
    · rw [zigzag_edges]; exact subset_univ _
  choose B _ sz align using make
  have test := law dir large paid _ id ((occupied_le l).trans few) zigzag B r align
    (fun i => (align i).1) (fun i => (sz i).ge)
  have same (i) : batchTable (original f l) id i = original f l i := by
    funext z
    have one : (univ.filter fun j : ↥(occupied l) => id j = i) = {i} := by
      ext j
      simp only [mem_filter,mem_univ,id_eq,true_and,mem_singleton]
    unfold batchTable subtotal
    rw [one,sum_singleton]
  simp only [same] at test
  exact ⟨B,sz,test,fun s => coded_opponent (F := original f l) test s (align s).1 (sz s).ge⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
