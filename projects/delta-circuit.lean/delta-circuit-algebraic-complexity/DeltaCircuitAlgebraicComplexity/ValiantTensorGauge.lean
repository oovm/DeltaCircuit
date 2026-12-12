import DeltaCircuitAlgebraicComplexity.ValiantGridMixtureObstruction

/-! Work with a single function on tensors of all finite formats.
The binary product law determines arbitrary bundles, including the
empty bundle; no direct-sum equality is needed for ordinary addition. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network

structure Format (I K : Type) where
  alphabet : Type
  finite : Fintype alphabet
  data : Tensor I alphabet K

variable {I K A B : Type} [Field K] [Fintype I] [DecidableEq I]

def box [Fintype A] (x : Tensor I A K) : Format I K := ⟨A, inferInstance, x⟩

def oneBox (I K : Type) [Field K] := box (fun _ : I → Unit => (1 : K))

def Format.pair (x y : Format I K) : Format I K :=
  letI := x.finite
  letI := y.finite
  box (tensor x.data y.data)

structure Gauge (I K : Type) [Field K] [Fintype I] [DecidableEq I] where
  val : Format I K → ℝ
  unit : val (oneBox I K) = 1
  zero : ∀ (A : Type) [Fintype A], val (box (0 : Tensor I A K)) = 0
  mono : ∀ {A B : Type} [Fintype A] [Fintype B] {x : Tensor I A K} {y : Tensor I B K},
    Restricts x y → val (box y) ≤ val (box x)
  add : ∀ {A : Type} [Fintype A] (x y : Tensor I A K),
    val (box (x+y)) ≤ val (box x) + val (box y)
  mul : ∀ x y : Format I K, val (x.pair y) = val x * val y

namespace Gauge

variable [Fintype A] (F : Gauge I K)

theorem one_le [Nonempty I] {x : Tensor I A K} (h : x ≠ 0) : 1 ≤ F.val (box x) :=
  F.unit.symm.le.trans (F.mono (extract_unit (Classical.arbitrary I) x h))

theorem renumber [Fintype B] (e : A ≃ B) (x : Tensor I A K) (y : Tensor I B K)
    (h : ∀ z, x z = y (fun i => e (z i))) : F.val (box x) = F.val (box y) := by
  have a := Blocks.select e.toEmbedding y
  have b := Blocks.select e.symm.toEmbedding x
  have back : (fun z : I → B => x (fun i => e.symm (z i))) = y := by
    funext z
    rw [h]
    simp
  apply le_antisymm
  · exact F.mono (show Restricts y x from (funext h).symm ▸ a)
  · exact F.mono (show Restricts x y from back ▸ b)

theorem product [Fintype B] (x : Tensor I A K) (y : Tensor I B K) :
    F.val (box (tensor x y)) = F.val (box x) * F.val (box y) :=
  F.mul (box x) (box y)

theorem finite_product {n : ℕ} (f : Fin n → Tensor I A K) :
    F.val (box (bundle f)) = ∏ i, F.val (box (f i)) := by
  induction n with
  | zero =>
    let e : (Fin 0 → A) ≃ Unit := Fintype.equivOfCardEq (by simp)
    rw [F.renumber e (bundle f) (fun _ => (1 : K)) (fun _ => by simp [bundle])]
    simpa [oneBox] using F.unit
  | succ n ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n+1) => A)).symm
    let t := fun i : Fin n => f i.succ
    have eq (z : I → Fin (n+1) → A) :
        bundle f z = tensor (f 0) (bundle t) (fun i => e (z i)) := by
      unfold bundle tensor
      rw [Fin.prod_univ_succ]
      rfl
    rw [F.renumber e _ _ eq, F.product, ih, Fin.prod_univ_succ]

theorem bundle_product {J : Type} [Fintype J] [DecidableEq J] (f : J → Tensor I A K) :
    F.val (box (bundle f)) = ∏ j, F.val (box (f j)) := by
  let k := Fintype.equivFin J
  let e := k.arrowCongr (Equiv.refl A)
  let t := fun i => f (k.symm i)
  have eq (z : I → J → A) : bundle f z = bundle t (fun i => e (z i)) := by
    unfold bundle
    exact (Fintype.prod_equiv k.symm _ _ fun _ => rfl).symm
  rw [F.renumber e _ _ eq, F.finite_product]
  exact Fintype.prod_equiv k.symm _ _ fun _ => rfl

end Gauge
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
