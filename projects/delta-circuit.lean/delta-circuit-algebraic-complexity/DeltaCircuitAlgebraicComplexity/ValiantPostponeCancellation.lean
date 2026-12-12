import DeltaCircuitAlgebraicComplexity.ValiantPendingTargets

/-! Delay all cancellations until the root, including those made in
different branches of the original proof tree. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Pricing
variable {d : ℕ} {K : Type} [Field K] {c r : ℝ} {x : Format (Arena d) K}

theorem postpone (p : Derives (rules d K c) x r) : Pending c x r := by
  induction p with
  | @bound a b hb m =>
    change Allowed d K c (.bound a b hb) at m
    cases m with
    | base h => exact (Forward.leaf h).pending
  | @scale a b k hk t m _ ih =>
    change Allowed d K c (.scale a b k hk) at m
    cases m with
    | base h =>
      cases h with
      | localMap f =>
        rw [one_mul]
        exact ih.map f
    | edge e _ => exact ih.cancel e
    | diagonal g s fits _ => exact ih.buy (.diagonal g s fits)
    | link g p _ => exact ih.buy (.link g p)
  | @add a b y t u m _ _ ih jh =>
    change Allowed d K c (.add a b y) at m
    cases m with
    | base h =>
      cases h with
      | sum => exact ih.add jh

def ForwardBound (d : ℕ) (K : Type) [Field K] (c : ℝ) : Prop :=
  ∀ ⦃u p r⦄, Targets d K c u p → Forward d K c u r → p ≤ r

theorem postpone_unit (h : Derives (rules d K c) (oneBox (Arena d) K) r) :
    ∃ u p, Targets d K c u p ∧ Forward d K c u (p*r) := by
  obtain ⟨u,p,a,t⟩ := postpone h
  exact ⟨u,p,a,t.rename (Equiv.punitProd u.alphabet).symm (fun _ => (one_mul _).symm)⟩

theorem ForwardBound.safe (b : ForwardBound d K c) :
    Safe (rules d K c) (oneBox (Arena d) K) := by
  intro r h
  obtain ⟨u,p,a,t⟩ := postpone_unit h
  exact le_of_mul_le_mul_left ((mul_one p).le.trans (b a t)) a.pos

theorem separation_of_forward (h : ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧
    ∃ c : ℝ, 0 < c ∧ ForwardBound d K c) : VF K ⊂ VBP K := by
  apply separation_of_no_discount
  intro N
  obtain ⟨d,hd,c,hc,b⟩ := h N
  exact ⟨d,hd,c,hc,b.safe⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
