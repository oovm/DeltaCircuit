import DeltaCircuitAlgebraicComplexity.ValiantLocalComposition

/-! A flat decomposition is an ordinary sum of local images of products
of signals. A term starts at the unit and has just one final decoder. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Pricing

variable {d : ℕ} {K A : Type} [Field K] [Fintype A]
  {c r : ℝ} {z : Format (Arena d) K}

inductive Stock (d : ℕ) (K : Type) [Field K] (c : ℝ) : Format (Arena d) K → ℝ → Prop where
  | empty : Stock d K c (oneBox _ _) 1
  | push {u v p q} (s : Stock d K c u p) (a : Supply d K c v q) :
      Stock d K c (u.pair v) (q*p)

inductive Flat (d : ℕ) (K : Type) [Field K] (c : ℝ) (A : Type) [Fintype A] :
    Tensor (Arena d) A K → ℝ → Prop where
  | zero : Flat d K c A 0 0
  | term {v p x} (s : Stock d K c v p) (f : Locally v (box x)) : Flat d K c A x p
  | plus {x y p q} (a : Flat d K c A x p) (b : Flat d K c A y q) :
      Flat d K c A (x+y) (p+q)

theorem Stock.forward (s : Stock d K c z r) : Forward d K c z r := by
  induction s with
  | empty => exact .leaf .unit
  | push _ a ih => exact ih.buy a

theorem Flat.forward {x : Tensor (Arena d) A K} (s : Flat d K c A x r) :
    Forward d K c (box x) r := by
  induction s with
  | zero => exact .leaf (.zero A)
  | term h f => exact h.forward.map f
  | plus _ _ i j => exact .sum i j

theorem Flat.unit : Flat d K c Unit (fun _ => 1) 1 := by
  exact .term .empty ⟨_, Idle.identity_action (fun _ : Arena d → Unit => (1 : K))⟩

theorem Flat.entries (x : Tensor (Arena d) A K) :
    Flat d K c A x (Fintype.card (Arena d → A)) := by
  classical
  have step (s : Finset (Arena d → A)) :
      Flat d K c A (∑ b ∈ s, atom b (x b)) s.card := by
    induction s using Finset.induction_on with
    | empty => simpa using (Flat.zero (d := d) (K := K) (c := c) (A := A))
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.card_insert_of_notMem hb, Nat.cast_add, Nat.cast_one,
        add_comm (s.card : ℝ)]
      exact .plus (.term .empty (atom_from_unit b (x b))) ih
  have eq : ∑ b, atom b (x b) = x := by
    funext y
    simp [Finset.sum_apply,atom]
  simpa only [eq, Finset.card_univ] using step Finset.univ

theorem Flat.leaf {hr : 0 ≤ r} (h : Basic (Arena d) K (.bound z r hr)) :
    @Flat d K _ c z.alphabet z.finite z.data r := by
  cases h with
  | unit => exact Flat.unit
  | zero A => exact Flat.zero (A := A)
  | entries _ x => exact Flat.entries x

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
