import DeltaCircuitAlgebraicComplexity.ValiantNetworkPricing
import DeltaCircuitAlgebraicComplexity.ValiantLoopDecoder

/-! A common label at the matrix slots can be copied to all exposed
ports using only the incident wires. Each local test sees its own
wire coordinates and the one common label, never a remote port. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Mixed Terminal

variable {d : ℕ} {Q K : Type} [Field K]

theorem trunk_slots (d : ℕ) : (Loop.trunk d).slots = List.range (d+1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Loop.trunk, Profile.slots, ih, List.range_succ (n := d+1)]
    rfl

def hub (d : ℕ) (a : Q) := share a (members d (Loop.trunk d))

theorem hub_slot (a r : Q) (i : Fin (d+1)) : hub d a r (.inl i) = r := by
  simp [hub, share, members, trunk_slots, i.isLt]

def accepts (a : Q) : Site d → Q × Assignment d Q → Q → Prop
  | .inl i, z, b => b = a ∧ ∀ p, endpoint p = i → z.2 p = z.1
  | .inr p, z, b => b = z.2 p

theorem incident (a : Q) (x : Assignment d Q) (p : Port d) :
    legs d a x (.inl (endpoint p)) p = x p := by
  simp [legs, pack, wire, share]

theorem accepts_iff (a r : Q) (x : Assignment d Q) (y : Site d → Q) :
    (∀ i, accepts a i (pair (hub d a) (legs d a) (r,x) i) (y i)) ↔
      x = (fun _ => r) ∧ (∀ i, y (.inl i) = a) ∧ (fun p => y (.inr p)) = fun _ => r := by
  have slot (i : Fin (d+1)) :
      accepts a (.inl i) (pair (hub d a) (legs d a) (r,x) (.inl i)) (y (.inl i)) ↔
        y (.inl i) = a ∧ ∀ p, endpoint p = i → x p = r := by
    simp only [accepts, pair, hub_slot]
    apply and_congr_right
    intro _
    exact forall_congr' fun p => forall_congr' fun h => by rw [← h, incident]
  have port (p : Port d) :
      accepts a (.inr p) (pair (hub d a) (legs d a) (r,x) (.inr p)) (y (.inr p)) ↔
        y (.inr p) = x p := by simp [accepts, pair, legs_port]
  constructor
  · intro h
    have val (p : Port d) : x p = r := ((slot _).mp (h (.inl (endpoint p)))).2 p rfl
    exact ⟨funext val, fun i => ((slot i).mp (h _)).1,
      funext fun p => ((port p).mp (h _)).trans (val p)⟩
  · rintro ⟨rfl, base, ends⟩ (i | p)
    · exact (slot i).mpr ⟨base i, fun _ _ => rfl⟩
    · exact (port p).mpr (congrFun ends p)

def diagonal (K : Type) [Field K] (d : ℕ) (Q : Type) [Fintype Q] : Table d Q K :=
  series K (fun r _ => r)

theorem fanout [Fintype Q] (K : Type) [Field K] (d : ℕ) (a : Q) :
    Restricts (tensor (array K (hub d a)) (array K (legs d a)))
      (pad a (diagonal K d Q)) := by
  classical
  refine ⟨fun i z b => if accepts a i z b then 1 else 0, ?_⟩
  funext y
  rw [← array_pair, action_array, Fintype.sum_prod_type]
  simp_rw [Fintype.prod_ite_zero, accepts_iff, Finset.prod_const_one]
  unfold pad diagonal series
  by_cases h : ∀ i, y (.inl i) = a
  · simp only [h, implies_true, true_and, ↓reduceIte]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (fun _ => r)]
    · simp [eq_comm]
    · intro x _ hx
      simp [hx]
    · simp
  · simp [h]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
