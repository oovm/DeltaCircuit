import DeltaCircuitAlgebraicComplexity.ValiantWireWeighted

/-! A list containing all crossing directions defeats every weighted layer
test on even blocks. This is a limitation of the test, not a realization. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset Reroute
open scoped Classical

namespace LayerLimit

variable {J D I : Type} [Fintype J] [Fintype D] [Fintype I]

def opposite (s : J × (D × Bool) → Bool) : Ends (J × (D × Bool)) Bool :=
  (s,fun e => !(s e))

theorem wide (s : J × (D × Bool) → Bool) :
    crossings (opposite s) = Fintype.card (J × (D × Bool)) := by
  unfold crossings
  rw [filter_true_of_mem,card_univ]
  intro e _
  simp [opposite]

omit [Fintype I] in
/-- The two wires in each pair point in opposite directions. Whichever
side is selected, both endpoints of one wire have to change sides. -/
theorem expensive {r : I → Ends (J × (D × Bool)) Bool} {time : J → ℕ} {d : I → J}
    {b : I → Bool} {B : I → J → Prop} (plan : Timed r time d b B) (i : I) :
    Fintype.card (D × Bool) ≤ changed (opposite (fun e => e.2.2)) (r i) := by
  let a : Ends (J × (D × Bool)) Bool := opposite (fun e => e.2.2)
  let wire (e : D) := (d i,e,b i)
  have row (e : D) : a.1 (wire e) ≠ (r i).1 (wire e) := by
    intro eq
    exact (plan.rows i (d i) (e,b i) eq.symm).1 rfl
  have col (e : D) : a.2 (wire e) ≠ (r i).2 (wire e) := by
    have h := (plan.block i (d i) (e,b i)).mpr (plan.seen i)
    simp [a,opposite,wire,h]
  have L := Fintype.card_le_of_injective
    (fun e => (⟨wire e,row e⟩ : Moved a.1 (r i).1))
    (fun _ _ h => congrArg (fun z => z.val.2.1) h)
  have R := Fintype.card_le_of_injective
    (fun e => (⟨wire e,col e⟩ : Moved a.2 (r i).2))
    (fun _ _ h => congrArg (fun z => z.val.2.1) h)
  simpa only [Fintype.card_prod,Fintype.card_bool,mul_two,changed,a] using Nat.add_le_add L R

theorem blind {c r : I → Ends (J × (D × Bool)) Bool}
    {time : J → ℕ} {d : I → J} {b : I → Bool} {B : I → J → Prop}
    (full : ∀ s, ∃ i, c i = opposite s) (plan : Timed r time d b B)
    {w : ℕ} (pos : 0 < w) :
    ∃ k, w ^ Fintype.card (D × Bool) ≤ layerCost c r w time d k := by
  obtain ⟨i,h⟩ := full (fun e => e.2.2)
  refine ⟨time (d i),?_⟩
  unfold layerCost
  refine le_trans ?_ (single_le_sum (f := fun j => if time (d j) = time (d i)
    then w ^ changed (c j) (r j) else 0) (fun _ _ => Nat.zero_le _) (mem_univ i))
  rw [ite_eq_left rfl,h]
  exact Nat.pow_le_pow_right pos (expensive plan i)

omit [Fintype J] [Fintype D] [Fintype I] in
theorem reorient {c : I → Ends (J × (D × Bool)) Bool}
    (full : ∀ s, ∃ i, c i = opposite s) (t : J × (D × Bool) → Bool) :
    ∀ s, ∃ i, orient t (c i) = opposite s := by
  intro s
  obtain ⟨i,h⟩ := full (fun e => if t e then !(s e) else s e)
  refine ⟨i,?_⟩
  rw [h]
  apply Prod.ext <;> funext e <;> cases he : t e <;> simp [opposite,orient,he]

end LayerLimit
end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
