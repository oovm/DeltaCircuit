import DeltaCircuitAlgebraicComplexity.ValiantGridSeparation

/-! An injection of sites gives a cost on the smaller network. At idle
sites we can use either a fixed basis vector or the all-ones vector.
Select one coordinate there, without summing its multiplicity in K. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Idle
open Cut
variable {I U J A B K : Type} [Field K] (e : I ⊕ U ≃ J)

def active (y : J → A) : I → A := fun i => y (e (.inl i))

def lift (f : Tensor I A K) : Tensor J A K := fun y => f (active e y)

theorem active_join (x : I → A) (z : U → A) : active e (join e x z) = x := by
  funext i
  simp [active, join]

theorem lift_ne [Nonempty I] {x : Tensor I A K} (h : x ≠ 0) : lift e x ≠ 0 := by
  intro bad
  apply h
  funext a
  simpa [lift, active_join] using congrFun bad (join e a (fun _ => a (Classical.arbitrary I)))

open scoped Classical in
def pin (a : A) (f : Tensor I A K) : Tensor J A K :=
  fun y => if ∀ t, y (e (.inr t)) = a then f (active e y) else 0

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype U] [Fintype A]

theorem select (a : A) (f : Tensor J A K) (L : I → A → B → K) (V : U → B → K) :
    Restricts f (fun y : J → B =>
      action (fun x => f (join e x (fun _ => a))) L (active e y) *
        ∏ t, V t (y (e (.inr t)))) := by
  classical
  refine ⟨fun j => Sum.elim L (fun t x y => if x = a then V t y else 0) (e.symm j), ?_⟩
  funext y
  unfold action
  rw [← Equiv.sum_comp (split e A).symm, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (fun _ => a)]
  · change f (join e x (fun _ => a)) * (∏ j, Sum.elim L
        (fun t x y => if x = a then V t y else 0) (e.symm j) (join e x (fun _ => a) j) (y j)) = _
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    simp [join, active, mul_assoc]
  · intro z _ hz
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hz
    rw [Finset.prod_eq_zero (Finset.mem_univ (e (.inr t))) ?_, mul_zero]
    change Sum.elim L (fun t x y => if x = a then V t y else 0)
      (e.symm (e (.inr t))) (join e x z (e (.inr t))) (y (e (.inr t))) = 0
    simp [join, ht]
  · simp

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype U] in
theorem identity_action [Fintype I] [DecidableEq I] (f : Tensor I A K) [DecidableEq A] :
    action f (fun _ a b => if a = b then 1 else 0) = f := by
  funext y
  simp [action, Fintype.prod_ite_zero, ← funext_iff]

theorem lift_mono [Nonempty I] {x : Tensor I A K} {y : Tensor I B K} (h : Restricts x y) :
    Restricts (lift e x) (lift e y) := by
  classical
  obtain ⟨L,rfl⟩ := h
  rcases isEmpty_or_nonempty A with empty | ha
  · refine ⟨fun _ _ _ => 0, ?_⟩
    have : IsEmpty (J → A) := ⟨fun v => empty.false (v (e (.inl (Classical.arbitrary I))))⟩
    funext y
    simp [action, lift]
  · obtain ⟨a⟩ := ha
    simpa [lift, active_join] using! select e a (lift e x) L (fun _ _ => 1)

def cost [Nonempty I] (P : Cost J K) : Cost I K where
  val f := P.val (lift e f)
  nonneg _ := P.nonneg _
  zero _ := P.zero _
  unit := P.unit
  mono h := P.mono (lift_mono e h)
  pair_add x y h := P.pair_add (lift e x) (lift e y) (lift_ne e h)
  bundle_add x h := P.bundle_add (fun i => lift e (x i)) (lift_ne e h)

theorem pin_price [Nonempty I] (P : Cost J K) (a : A) (f : Tensor I A K) :
    (cost e P).val f = P.val (pin e a f) := by
  classical
  let L (_ : I) (x y : A) : K := if x = y then 1 else 0
  have idf : action f L = f := identity_action f
  have left : (fun x => lift e f (join e x (fun _ => a))) = f := by
    funext x; simp [lift, active_join]
  have right : (fun x => pin e a f (join e x (fun _ => a))) = f := by
    funext x; simp [pin, active_join, join]
  apply le_antisymm
  · apply P.mono
    simpa only [right, idf, Finset.prod_const_one, mul_one] using!
      select e a (pin e a f) L (fun _ _ => 1)
  · apply P.mono
    have h := select e a (lift e f) L (fun _ y => if y = a then 1 else 0)
    rw [left, idf] at h
    convert h using 1
    funext y
    by_cases hy : ∀ t, y (e (.inr t)) = a <;> simp [pin, Fintype.prod_ite_zero, hy]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Idle
