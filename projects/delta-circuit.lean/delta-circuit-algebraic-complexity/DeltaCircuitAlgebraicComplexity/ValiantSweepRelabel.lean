import DeltaCircuitAlgebraicComplexity.ValiantSweepPanel
import Mathlib.Algebra.Group.Fin.Basic

/-! Average a single experiment over coordinatewise renamings. A common
renaming of both ports preserves every cut and every mismatch. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W X K : Type} [Field K] {d r : ℕ} {c : Side} {F : Ports W d → K}

abbrev Names (W : Type) (d : ℕ) := Fin d → Equiv.Perm W

def renamePorts (p : Names W d) (z : Ports W d) : Ports W d :=
  (fun i => p i (z.1 i),fun i => p i (z.2 i))

theorem rename_off (p : Names W d) (z : Ports W d) : Off (renamePorts p z) ↔ Off z := by
  unfold Off
  apply not_congr
  exact ⟨fun h => funext fun i => (p i).injective (congrFun h i),
    fun h => funext fun i => congrArg (p i) (congrFun h i)⟩

theorem rename_read (p : Names W d) (h : Readable c r F) :
    Readable c r (F ∘ renamePorts p) := by
  obtain ⟨t,le,rep⟩ := h
  refine ⟨t,le,?_⟩
  convert pull_table rep (renamePorts p) (renamePorts p) using 1
  funext x y
  apply congrArg F
  apply Prod.ext <;> funext i
  · cases h : c i.val <;> simp [join,renamePorts,h]
  · cases h : c (i.val+1) <;> simp [join,renamePorts,h]

variable [Fintype W] [Fintype X]

/-- Choose a Latin square on any nonempty finite alphabet. Its auxiliary
addition imposes no algebraic structure on the table or its coefficients. -/
theorem regular_names (a : W) (d : ℕ) :
    ∃ p : PathWord W d → Names W d, ∀ z : PathWord W d,
      Function.Bijective (fun s => fun i => p s i (z i)) := by
  let : NeZero (Fintype.card W) := ⟨ne_of_gt (Fintype.card_pos_iff.mpr ⟨a⟩)⟩
  let e := Fintype.equivFin W
  let shift := fun b => e.trans ((Equiv.addRight (e b)).trans e.symm)
  refine ⟨fun s i => shift (s i),fun z => ?_⟩
  have eq : (fun s : PathWord W d => fun i => shift (s i) (z i)) =
      (Equiv.piCongrRight (fun i => shift (z i))).toFun := by
    funext s i
    change e.symm (e (z i) + e (s i)) = e.symm (e (s i) + e (z i))
    rw [add_comm]
  rw [eq]
  exact Equiv.bijective _

/-- Count all labelled occurrences, including multiplicities when the
experiment does not sample distinct paths. -/
theorem orbit_bound (a : W) (f : Ports W d → K) (sample : X → PathWord W d)
    (bound : ∀ p : Names W d, (live (line ∘ sample) (f ∘ renamePorts p)).card ≤ r) :
    Fintype.card X * (live line f).card ≤ Fintype.card W ^ d * r := by
  obtain ⟨p,hp⟩ := regular_names a d
  let hit := fun z : PathWord W d => if f (line z) ≠ 0 then (1 : ℕ) else 0
  have column (x : X) :
      ∑ s, hit (fun i => p s i (sample x i)) = (live line f).card := by
    refine (Equiv.sum_comp (Equiv.ofBijective _ (hp (sample x))) hit).trans ?_
    simp only [hit,← sum_filter,sum_const,smul_eq_mul,mul_one,live]
  have row (s : PathWord W d) :
      ∑ x, hit (fun i => p s i (sample x i)) ≤ r := by
    simp only [hit,← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact bound (p s)
  have all := sum_le_sum (s := univ) fun s _ => row s
  rw [sum_comm] at all
  simpa only [column,sum_const,card_univ,smul_eq_mul,Fintype.card_fun,Fintype.card_fin] using all

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
