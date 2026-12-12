import DeltaCircuitAlgebraicComplexity.ValiantPriceEnvelope

/-! Coordinate bounds from basis expansion make the tensor derivation
system total. Any safe extension of the basic rules yields a seed. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Pricing
open Set

variable {I K : Type} [Field K] [Fintype I] [DecidableEq I]

inductive Basic (I K : Type) [Field K] [Fintype I] [DecidableEq I] :
    Rule (Format I K) → Prop where
  | unit : Basic I K (.bound (oneBox I K) 1 zero_le_one)
  | zero (A : Type) [Fintype A] : Basic I K (.bound (box (0 : Tensor I A K)) 0 le_rfl)
  | entries (A : Type) [Fintype A] (x : Tensor I A K) :
    Basic I K (.bound (box x) (Fintype.card (I → A)) (Nat.cast_nonneg _))
  | localMap {A B : Type} [Fintype A] [Fintype B] {x : Tensor I A K} {y : Tensor I B K}
      (h : Restricts x y) : Basic I K (.scale (box x) (box y) 1 zero_lt_one)
  | sum {A : Type} [Fintype A] (x y : Tensor I A K) :
    Basic I K (.add (box x) (box y) (box (x+y)))

theorem Basic.valid [Nonempty I] (S : Seed I K) {q : Rule (Format I K)}
    (h : Basic I K q) : Rule.holds S.val q := by
  cases h with
  | unit => exact S.unit.le
  | zero A => exact (S.zero A).le
  | entries A x =>
    have le := S.raw_upper (oneBox I K) x
    rw [S.unit, mul_one, Seed.raw, S.pair_comm, S.pair_unit] at le
    exact le
  | localMap h => exact (S.mono h).trans_eq (one_mul _).symm
  | sum x y => exact S.add x y

variable {R : Set (Rule (Format I K))}

def Extends (R : Set (Rule (Format I K))) := ∀ ⦃q⦄, Basic I K q → q ∈ R

theorem Extends.total (h : Extends R) : Total R := by
  intro x
  let := x.finite
  exact ⟨_,.bound (h (.entries _ x.data))⟩

theorem Extends.unit (h : Extends R) : Derives R (oneBox I K) 1 :=
  .bound (h .unit)

def Extends.seed (h : Extends R) (ok : Safe R (oneBox I K)) : Seed I K where
  val := envelope R
  unit := (ok.solution h.total h.unit).1
  zero A := by
    intro
    exact le_antisymm (h.total.satisfies _ (h (.zero A))) (h.total.nonneg _)
  mono := by
    intro A B iA iB x y r
    have le : envelope R (box y) ≤ 1 * envelope R (box x) :=
      h.total.satisfies _ (h (.localMap r))
    rwa [one_mul] at le
  add := by
    intro A iA x y
    exact h.total.satisfies _ (h (.sum x y))

theorem Extends.seed_valid (h : Extends R) (ok : Safe R (oneBox I K)) :
    ∀ q ∈ R, Rule.holds (h.seed ok).val q := h.total.satisfies

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Pricing
