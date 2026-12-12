import DeltaCircuitAlgebraicComplexity.ValiantSeedStates

/-! A single multiplicative gauge inherits every homogeneous linear
inequality that holds after adjoining any tensor background. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Seed
open Projective Set

variable {I K : Type} [Field K] [Fintype I] [DecidableEq I]
  {S : Seed I K} {f : Format I K → ℝ}

theorem states_zero (hf : f ∈ S.states) (x : Format I K) (hx : x.data = 0) :
    f x = 0 := by
  let := x.finite
  have eq (z : Format I K) : S.raw z x = 0 := by
    change S.raw z (box x.data) = 0
    rw [hx, S.raw_zero]
  exact le_antisymm (holds hf (ev x) 0 fun z => (eq z).le)
    (holds hf 0 (ev x) fun z => (eq z).ge)

def asSeed (hf : f ∈ S.states) : Seed I K where
  val := f
  unit := hf.1
  zero A := by intro; exact states_zero hf _ rfl
  mono := by
    intro A B iA iB x y h
    exact holds hf (ev (box y)) (ev (box x)) fun z => S.raw_mono z h
  add := by
    intro A iA x y
    exact holds hf (ev (box (x+y))) (ev (box x) + ev (box y)) fun z => S.raw_add z x y

theorem mul_of_shift (hf : f ∈ S.states)
    (hm : ∀ a : Format I K, a.data ≠ 0 → ∀ x, f (a.pair x) = f a * f x)
    (a x : Format I K) : f (a.pair x) = f a * f x := by
  by_cases ha : a.data = 0
  · have h : (a.pair x).data = 0 := by
      funext y
      change tensor a.data x.data y = 0
      simp [tensor,ha]
    rw [states_zero hf _ h, states_zero hf _ ha, zero_mul]
  exact hm a ha x

theorem extract_gauge [Nonempty I] (S : Seed I K) :
    ∃ F : Gauge I K, F.val ∈ S.states := by
  obtain ⟨f,hf,hm⟩ := Projective.extract Format.pair {a : Format I K | a.data ≠ 0}
    S.states_compact ⟨_, S.mem_states⟩ (slice_convex _ _)
    (fun _ h => states_pos h) (fun _ h => states_shift h)
    (fun _ h a b => agrees h _ _ fun z => S.raw_swap z a b)
    (fun _ h a b x => agrees h _ _ fun z => S.raw_comm z a b x)
  exact ⟨{ asSeed hf with mul := mul_of_shift hf hm }, hf⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Seed
