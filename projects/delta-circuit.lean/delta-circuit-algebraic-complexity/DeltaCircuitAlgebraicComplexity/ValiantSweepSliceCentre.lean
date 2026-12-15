import DeltaCircuitAlgebraicComplexity.ValiantSweepSliceRepair

/-! All batches use the same interpolation. A designated centre forces
a different original subtotal to resist low-cost off-diagonal repair. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W X J I K : Type} [Field K] [Fintype W] [Fintype X] [Fintype J] [Fintype I]
  {d p n L r m b : ℕ} {f : J → Ports W d → K} {l : J → J} {a y : W}
  {c : Side} {A : I → Finset (Fin d)} {F : I → Ports W d → K}

theorem selected_support {P : Pin d → Interpolator W K} {e : Fin d → X ↪ W}
    (apart : ApartPins P) (clear : ∀ z, Clear P (liftPorts e z))
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (hd : mergeWidth p L ≤ d)
    (pos : 1 ≤ L) (wide : 13+4*4^d ≤ Fintype.card W) (ratio : Fintype.card W ≤ 4*Fintype.card X)
    (few : Fintype.card J ≤ Fintype.card W^p) (cap : Fintype.card J*n ≤ Fintype.card W^p)
    (dir : ↥(occupied l) → Side) (large : ∀ j, Route d (mergeWidth p L) (dir j))
    (H : ↥(occupied l) → Ports W d → K) (low : ∀ i, Readable (dir i) (Fintype.card W^p) (H i))
    (same : ∀ i z, Off z → H i z = original f l i z) :
    Fintype.card X^d < 2*(live line (fun z => ∑ i, selected P e (H i) z)).card := by
  have quiet (z) (bad : Off z) : ∑ i, H i z = 0 := by
    rw [sum_congr rfl (fun j _ => same j z bad),fiber_sum,← eq,diagonal_input,ite_eq_right bad]
  have lower := selected_live apart clear quiet (routed_support eq ok cap dir large H low same)
  have loss := port_loss hd pos wide ratio few cap
  rw [show (fun z => ∑ i, selected P e (H i) z) = selected P e (fun z => ∑ i, H i z)
    from (selected_sum P e H univ).symm]
  omega

def SliceLaw (P : Pin d → Interpolator W K) (e : Fin d → X ↪ W) (g : J → Ports W d → K) (m p : ℕ) : Prop :=
  let w := Fintype.card W
  let t := Fintype.card X
  ∀ (dir : J → Side), (∀ j, Route d m (dir j)) →
    (∀ j, ¬ Unfillable (g j) (dir j) (w^p)) →
    ∀ (I : Type) [Fintype I] [DecidableEq I] (tag : J → I), Fintype.card I ≤ w^p →
    ∀ (c : Side) (A : I → Finset (Fin d)) (r : ℕ), (∀ j, Aligned (A (tag j)) c (dir j)) →
    (∀ i, A i ⊆ across d c) → (∀ i, errorWidth (p+1) r ≤ (A i).card) →
    CentreTest (fun i => selected P e (batchTable g tag i)) A c (t^(2*(p+1))) (3*(p+1)+1) r

theorem selected_centre {P : Pin d → Interpolator W K} {e : Fin d → X ↪ W}
    (apart : ApartPins P) (clear : ∀ z, Clear P (liftPorts e z))
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (hd : mergeWidth p L ≤ d)
    (pos : 1 ≤ L) (wide : 13+4*4^d ≤ Fintype.card W) (ratio : Fintype.card W ≤ 4*Fintype.card X)
    (room : 4^p ≤ Fintype.card X) (base : 32+8*2^d ≤ Fintype.card X)
    (few : Fintype.card J ≤ Fintype.card W^p) (cap : Fintype.card J*n ≤ Fintype.card W^p) :
    SliceLaw P e (original f l) (mergeWidth p L) p := by
  intro dir large paid I _ _ tag count c A r align cross sz
  choose H cost same using fun j => off_pick (paid j)
  let t := Fintype.card X
  let V := fun j => selected P e (H j)
  let B := fun i => selected P e (batchTable (original f l) tag i)
  have raised := code_budget room ratio
  have cnt := count.trans raised
  have agree (i z) (bad : Off z) : batchTable V tag i z = B i z := by
    unfold B batchTable
    rw [selected_sum]
    exact sum_congr rfl (fun j _ => selected_agree apart clear (same j) z bad)
  have all (z) : ∑ i, batchTable V tag i z = ∑ j, V j z :=
    sum_fiberwise univ tag (fun j => V j z)
  have rich : t^d < 2*(live line (fun z => ∑ i, batchTable V tag i z)).card := by
    simp only [all]
    exact selected_support apart clear eq ok hd pos wide ratio few cap dir large H cost same
  have zero (z) (bad : Off z) : ∑ i, B i z = 0 := by
    have quiet (x) (hx : Off x) : ∑ j, H j x = 0 := by
      rw [sum_congr rfl (fun j _ => same j x hx),fiber_sum,← eq,diagonal_input,ite_eq_right hx]
    rw [← sum_congr rfl (fun i _ => agree i z bad),all]
    change subtotal (fun j => selected P e (H j)) univ z = 0
    rw [← selected_sum,selected_diag (F := subtotal H univ) apart clear quiet]
    exact quiet _ (lift_off e bad)
  have native (i) : WindowLow (A i) c (t^(2*(p+1))) (batchTable V tag i) := by
    let R := univ.filter fun j => tag j = i
    have one (j) (hj : j ∈ R) : WindowLow (A i) c (t^(p+1)) (V j) := by
      have al := align j
      rw [(mem_filter.mp hj).2] at al
      exact aligned_low al (read_raise (selected_read P e (cost j)) raised)
    obtain ⟨u,le,h⟩ := WindowLow.sum R one
    have lim : R.card*t^(p+1) ≤ t^(2*(p+1)) := by
      rw [two_mul,pow_add t (p+1) (p+1)]
      exact Nat.mul_le_mul_right _ ((card_le_univ R).trans ((occupied_le l).trans (few.trans raised)))
    exact ⟨u,le.trans (Nat.mul_le_mul_left _ lim),h⟩
  refine ⟨fun i => ⟨_,fits_self (native i) (agree i)⟩,?_⟩
  intro dir' S sub size
  have lim := batch_scale (by omega : 3 ≤ Fintype.card X) cnt
  exact fixed_disagreement zero rich agree native cross sz sub size (by omega) (by omega)
    (centre_limit (by omega) cnt) base

theorem slice_opponent {P : Pin d → Interpolator W K} {e : Fin d → X ↪ W}
    {U : Pin d → Submodule K (W → K)}
    (apart : ApartPins P) (good : Restores P U) (clear : ∀ z, Clear P (liftPorts e z))
    (law : CentreTest (fun i => selected P e (F i)) A c b p r)
    (s : I) (sub : A s ⊆ across d c) (sz : 4*p+2+r ≤ (A s).card) :
    ∃ i, i ≠ s ∧ Incompatible (A i) (A s) c c b p r (Fintype.card I) (selected P e (F i)) ∧
      SliceLower (F i) c b U := by
  obtain ⟨i,ne,hard⟩ := centre_opponent law s sub sz
  exact ⟨i,ne,hard,slice_repair apart good clear (selected_unfillable hard)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
