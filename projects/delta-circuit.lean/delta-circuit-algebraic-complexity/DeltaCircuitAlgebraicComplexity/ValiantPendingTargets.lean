import DeltaCircuitAlgebraicComplexity.ValiantGridForward

/-! Complete the two sides of an ordinary sum with one another's
open demands before adding them. The same product pays both sides. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Pricing
variable {d : ℕ} {K A : Type} [Field K] [Fintype A] {c p q r s : ℝ}
  {x y u v : Format (Arena d) K}

inductive Targets (d : ℕ) (K : Type) [Field K] (c : ℝ) : Format (Arena d) K → ℝ → Prop where
  | empty : Targets d K c (oneBox _ _) 1
  | single (e : Fin d) : Targets d K c (demand K e) (Real.exp (2/c))
  | pair {u v : Format (Arena d) K} {p q : ℝ} (a : Targets d K c u p) (b : Targets d K c v q) :
      Targets d K c (u.pair v) (p*q)

theorem Targets.pos (a : Targets d K c u p) : 0 < p := by
  induction a with
  | empty => exact zero_lt_one
  | single => exact Real.exp_pos _
  | pair _ _ i j => exact mul_pos i j

theorem Targets.supply (a : Targets d K c u p) (h : Forward d K c x r) :
    Forward d K c (x.pair u) (p*r) := by
  induction a generalizing x r with
  | empty => rw [one_mul]; exact h.right_unit
  | single e => exact h.buy (.target e)
  | pair a b i j =>
    have t := (j (i h)).assoc
    rw [mul_assoc, mul_left_comm]
    exact t

def Pending (c : ℝ) (x : Format (Arena d) K) (r : ℝ) : Prop :=
  ∃ u p, Targets d K c u p ∧ Forward d K c (x.pair u) (p*r)

theorem Forward.pending (h : Forward d K c x r) : Pending c x r :=
  ⟨_,_,.empty, by rw [one_mul]; exact h.right_unit⟩

theorem Pending.map (h : Pending c x r) (f : Locally x y) : Pending c y r := by
  obtain ⟨u,p,a,t⟩ := h
  let := x.finite
  let := u.finite
  change Restricts x.data y.data at f
  exact ⟨u,p,a,(t.comm.map (y := u.pair y) (f.left u.data)).comm⟩

theorem Pending.buy (h : Pending c x r) (b : Supply d K c y s) :
    Pending c (x.pair y) (s*r) := by
  obtain ⟨u,p,a,t⟩ := h
  refine ⟨u,p,a,?_⟩
  rw [mul_left_comm]
  exact (t.buy b).swap_last

theorem Pending.cancel (e : Fin d) (h : Pending c (x.pair (demand K e)) r) :
    Pending c x ((Real.exp (2/c))⁻¹ * r) := by
  obtain ⟨u,p,a,t⟩ := h
  refine ⟨_,_,.pair (.single e) a,?_⟩
  rw [mul_comm (Real.exp _) p, mul_assoc, ← mul_assoc (Real.exp _),
    mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
  exact t.assoc

theorem Pending.add {a b : Tensor (Arena d) A K}
    (h : Pending c (box a) r) (k : Pending c (box b) s) :
    Pending c (box (a+b)) (r+s) := by
  obtain ⟨u,p,i,t⟩ := h
  obtain ⟨v,q,j,w⟩ := k
  let := u.finite
  let := v.finite
  have left := (j.supply t).assoc
  have right := (i.supply w).swap_last.assoc
  refine ⟨_,_,.pair i j,?_⟩
  have eq : tensor (a+b) (tensor u.data v.data) =
      tensor a (tensor u.data v.data) + tensor b (tensor u.data v.data) := by
    funext z
    simp [tensor,add_mul]
  change Forward d K c (box (tensor (a+b) (tensor u.data v.data))) _
  rw [eq, mul_add, mul_assoc, mul_assoc, mul_left_comm p q r]
  exact .sum left right

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
