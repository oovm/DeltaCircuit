import DeltaCircuitAlgebraicComplexity.ValiantNetworkIdle

/-! One finite set contains a separate copy of each slot at each
possible point. All layouts have literally the same terminal tensors
after fixing the idle coordinates. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Terminal
variable {I U J A K : Type} [Field K] {d : ℕ}

namespace Idle

def image (e : I ⊕ U ≃ J) (S : I → Prop) (j : J) : Prop :=
  Sum.elim S (fun _ => False) (e.symm j)

theorem pin_share [Fintype A] (K : Type) [Field K] (e : I ⊕ U ≃ J) (a : A) (S : I → Prop) :
    pin e a (array K (share a S)) = array K (share a (image e S)) := by
  classical
  funext y
  have eq (r : A) : share a (image e S) r = y ↔
      (∀ t, y (e (.inr t)) = a) ∧ share a S r = active e y := by
    rw [funext_iff, ← e.forall_congr_right]
    simp only [Sum.forall, image, share, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr, ↓reduceIte, active, funext_iff]
    exact and_comm.trans (and_congr_left' (forall_congr' fun _ => eq_comm))
  unfold pin array
  by_cases h : ∀ t, y (e (.inr t)) = a
  · rw [ite_eq_left h]
    exact Finset.sum_congr rfl fun r _ => by simp [eq r, h]
  · rw [ite_eq_right h]
    exact (Finset.sum_eq_zero fun r _ => by simp [eq r, h]).symm

end Idle

namespace Grid

abbrev Point (d : ℕ) := Fin d → Fin (d/3+1)
abbrev Slot (d : ℕ) := Fin (d+1) × Point d
abbrev Arena (d : ℕ) := Slot d ⊕ Port d
abbrev Rest (g : Grid d) := {x : Slot d // x.2 ≠ g x.1}

def place (g : Grid d) : Site d ⊕ Rest g ≃ Arena d where
  toFun
    | .inl (.inl i) => .inl (i, g i)
    | .inl (.inr p) => .inr p
    | .inr x => .inl x.val
  invFun
    | .inl x => if h : x.2 = g x.1 then .inl (.inl x.1) else .inr ⟨x,h⟩
    | .inr p => .inl (.inr p)
  left_inv := by
    rintro ((i | p) | ⟨x,h⟩)
    · simp
    · rfl
    · simp [h]
  right_inv := by
    rintro (⟨i,v⟩ | p)
    · by_cases h : v = g i <;> simp [h]
    · rfl

open scoped Classical in
def fixed (a : A) (f : Table d A K) : Tensor (Arena d) A K :=
  fun y => if ∀ x, y (.inl x) = a then f (fun p => y (.inr p)) else 0

theorem pin_pad (g : Grid d) (a : A) (f : Table d A K) :
    Idle.pin (place g) a (pad a f) = fixed a f := by
  classical
  funext y
  have split : (∀ x : Slot d, y (.inl x) = a) ↔
      (∀ t : Rest g, y (.inl t.val) = a) ∧ (∀ i, y (.inl (i,g i)) = a) := by
    constructor
    · exact fun h => ⟨fun t => h _, fun i => h _⟩
    · rintro ⟨h,k⟩ ⟨i,v⟩
      by_cases hv : v = g i
      · subst v; exact k i
      · exact h ⟨(i,v), hv⟩
  unfold Idle.pin fixed pad
  simp only [Idle.active, place, Equiv.coe_fn_mk, split, ite_and]
  by_cases h : ∀ t : Rest g, y (.inl t.val) = a <;>
    by_cases k : ∀ i, y (.inl (i,g i)) = a <;> simp [h,k]

variable [Fintype A] (P : Cost (Arena d) K)

def atGrid (g : Grid d) := Idle.cost (place g) P

theorem common (g : Grid d) (a : A) (f : Table d A K) :
    (atGrid P g).val (pad a f) = P.val (fixed a f) := by
  rw [atGrid, Idle.pin_price _ _ a, pin_pad]

theorem shared (g : Grid d) (a : A) (S : Site d → Prop) :
    (atGrid P g).val (array K (share a S)) =
      P.val (array K (share a (Idle.image (place g) S))) := by
  rw [atGrid, Idle.pin_price _ _ a, Idle.pin_share]

end Grid
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
