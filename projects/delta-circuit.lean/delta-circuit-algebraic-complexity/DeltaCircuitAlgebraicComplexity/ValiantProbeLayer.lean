import DeltaCircuitAlgebraicComplexity.ValiantProbeReset

/-! A full transition pays for the entries varying with the probe index.
All other entries may have independent nonzero perturbations. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.ProbeSpace
open Submodule Module Finset
open scoped Classical

variable {K I J Q : Type} [Field K] [Fintype I] [Fintype J] [Fintype Q]
  {A : Space K I} {H : Space K J} {f : Q → Profile K I J}

def transition (f : Q → Profile K I J) (M : Q × Q → Profile K I J) (b : Q) :=
  ∑ a : Q, f a * M (a,b)

theorem layer (c : ∀ q, Covered A H (f q)) (cap : finrank K A ≤ 2*Fintype.card Q)
    (M : Q × Q → Profile K I J) (fixed : ∀ z, ∃ v, ∀ i, (M z i).snd = v)
    (cost : Q × Q → ℕ) (free : ∀ z, cost z = 0 → Flat (M z)) :
    ∃ B : Space K I, ∃ L : Space K J, (∀ q, Covered B L (transition f M q)) ∧
      finrank K B ≤ 2 * Fintype.card Q ∧
      weight Q B L ≤ weight Q A H + 4 * Fintype.card Q * (∑ z, cost z) := by
  have localStep (z : Q × Q) :
      ∃ U : Space K I, ∃ V : Space K J, finrank K U ≤ cost z ∧
        finrank K V ≤ 2 * Fintype.card Q * cost z ∧
        Covered (A ⊔ U) (H ⊔ V) (f z.1 * M z) := by
    by_cases zero : cost z = 0
    · refine ⟨⊥,⊥,by simp,by simp,?_⟩
      exact ((c z.1).flat_mul (free z zero)).mono le_sup_left le_sup_left
    obtain ⟨U,V,a,b,h⟩ := (c z.1).mul (M z) (fixed z)
    have pos : 1 ≤ cost z := Nat.pos_of_ne_zero zero
    exact ⟨U,V,a.trans pos,b.trans (cap.trans (Nat.le_mul_of_pos_right _ pos)),h⟩
  choose U V a b step using localStep
  obtain ⟨S,ls,ds⟩ := gather U
  obtain ⟨T,lt,dt⟩ := gather V
  have next (q : Q) : Covered (A ⊔ S) (H ⊔ T) (transition f M q) := by
    apply covered_sum
    intro j _
    exact (step (j,q)).mono (sup_le_sup_left (ls _) _) (sup_le_sup_left (lt _) _)
  obtain ⟨B,L,ok,small,le⟩ := reset next
  refine ⟨B,L,ok,small,le.trans ?_⟩
  have col := (sup_dim A S).trans (Nat.add_le_add_left (ds.trans (sum_le_sum (fun z _ => a z))) _)
  have row := dt.trans (sum_le_sum (fun z _ => b z))
  rw [← mul_sum] at row
  have upper := (sup_dim H T).trans (Nat.add_le_add_left row _)
  unfold weight
  apply (Nat.add_le_add upper (Nat.mul_le_mul_left _ col)).trans
  exact le_of_eq (by ring)

end DeltaCircuit.AlgebraicComplexity.Valiant.ProbeSpace
