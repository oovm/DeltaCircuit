import DeltaCircuitAlgebraicComplexity.ValiantTensorContext

/-! Context tests use ordinary subadditivity and local restrictions only.
Products of alphabets need not be identified on the nose. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network

structure Seed (I K : Type) [Field K] [Fintype I] [DecidableEq I] where
  val : Format I K → ℝ
  unit : val (oneBox I K) = 1
  zero : ∀ (A : Type) [Fintype A], val (box (0 : Tensor I A K)) = 0
  mono : ∀ {A B : Type} [Fintype A] [Fintype B] {x : Tensor I A K} {y : Tensor I B K},
    Restricts x y → val (box y) ≤ val (box x)
  add : ∀ {A : Type} [Fintype A] (x y : Tensor I A K),
    val (box (x+y)) ≤ val (box x) + val (box y)

namespace Seed
variable {I K A : Type} [Field K] [Fintype I] [DecidableEq I] (S : Seed I K)

theorem renumber {B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (x : Tensor I A K) (y : Tensor I B K)
    (h : ∀ z, x z = y (fun i => e (z i))) : S.val (box x) = S.val (box y) := by
  have a := Blocks.select e.toEmbedding y
  have b := Blocks.select e.symm.toEmbedding x
  have back : (fun z : I → B => x (fun i => e.symm (z i))) = y := by
    funext z
    rw [h]
    simp
  apply le_antisymm
  · exact S.mono (show Restricts y x from (funext h).symm ▸ a)
  · exact S.mono (show Restricts x y from back ▸ b)

theorem pair_comm (x y : Format I K) :
    S.val (x.pair y) = S.val (y.pair x) := by
  let := x.finite
  let := y.finite
  exact S.renumber (Equiv.prodComm _ _) (tensor x.data y.data) (tensor y.data x.data)
    (fun _ => mul_comm _ _)

theorem pair_assoc (x y z : Format I K) :
    S.val ((x.pair y).pair z) = S.val (x.pair (y.pair z)) := by
  let := x.finite
  let := y.finite
  let := z.finite
  exact S.renumber (Equiv.prodAssoc _ _ _) (tensor (tensor x.data y.data) z.data)
    (tensor x.data (tensor y.data z.data)) (fun _ => mul_assoc _ _ _)

theorem pair_unit (x : Format I K) :
    S.val (x.pair (oneBox I K)) = S.val x := by
  let := x.finite
  exact S.renumber (Equiv.prodPUnit x.alphabet) (tensor x.data (oneBox I K).data)
    x.data (fun _ => mul_one _)

def raw (z x : Format I K) := S.val (z.pair x)

theorem raw_unit (z : Format I K) : S.raw z (oneBox I K) = S.val z :=
  S.pair_unit z

theorem raw_shift (z a x : Format I K) : S.raw z (a.pair x) = S.raw (z.pair a) x :=
  (S.pair_assoc z a x).symm

theorem raw_swap (z a b : Format I K) : S.raw z (a.pair b) = S.raw z (b.pair a) := by
  let := z.finite
  let := a.finite
  let := b.finite
  exact S.renumber (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))
    (tensor z.data (tensor a.data b.data)) (tensor z.data (tensor b.data a.data))
    (fun _ => congrArg (_ * ·) (mul_comm _ _))

theorem raw_comm (z a b x : Format I K) :
    S.raw z (a.pair (b.pair x)) = S.raw z (b.pair (a.pair x)) := by
  let := z.finite
  let := a.finite
  let := b.finite
  let := x.finite
  let e : a.alphabet × (b.alphabet × x.alphabet) ≃ b.alphabet × (a.alphabet × x.alphabet) :=
    ⟨fun v => (v.2.1,v.1,v.2.2), fun v => (v.2.1,v.1,v.2.2), fun _ => rfl, fun _ => rfl⟩
  exact S.renumber (Equiv.prodCongr (Equiv.refl _) e)
    (tensor z.data (tensor a.data (tensor b.data x.data)))
    (tensor z.data (tensor b.data (tensor a.data x.data)))
    (fun _ => congrArg (_ * ·) (mul_left_comm _ _ _))

end Seed
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
