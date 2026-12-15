import DeltaCircuitAlgebraicComplexity.ValiantSweepBlockContrast
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! In each experiment choose one end of every edge and a replacement
letter there. The full alternating difference detects the target even
if every term was allowed a different edge on which to be blind. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W K I : Type} [Field K] {d : ℕ} {x y : PathWord W d} {s : Fin d → Bool}
  {g : Ports W d → K} {f : I → Ports W d → K} {a b : W}

def faultCube (x y : PathWord W d) (s : Fin d → Bool) (T : Finset (Fin d)) : Ports W d :=
  (fun i => if i ∈ T ∧ s i = false then y i else x i,
   fun i => if i ∈ T ∧ s i = true then y i else x i)

theorem faultCube_breaks (diff : ∀ i, x i ≠ y i) (s : Fin d → Bool) (T : Finset (Fin d)) :
    breaksAt (faultCube x y s T) = T := by
  ext i
  simp only [breaksAt,mem_filter,mem_univ,true_and]
  cases h : s i <;> by_cases hi : i ∈ T <;>
    simp [faultCube,h,hi,diff i,(diff i).symm]

def faultDifference (x y : PathWord W d) (s : Fin d → Bool) (g : Ports W d → K) : K :=
  ∑ T ∈ (univ : Finset (Fin d)).powerset, (-1 : K)^T.card * g (faultCube x y s T)

theorem faultDifference_zero (i : Fin d)
    (blind : ∀ T : Finset (Fin d), i ∉ T →
      g (faultCube x y s (insert i T)) = g (faultCube x y s T)) :
    faultDifference x y s g = 0 := by
  let A := (univ : Finset (Fin d)).erase i
  have hi : i ∉ A := notMem_erase _ _
  have all : insert i A = univ := insert_erase (mem_univ _)
  unfold faultDifference
  rw [← all,sum_powerset_insert hi,← sum_add_distrib]
  apply sum_eq_zero
  intro T ht
  have miss : i ∉ T := fun h => hi (mem_powerset.mp ht h)
  rw [blind T miss,card_insert_of_notMem miss,pow_succ]
  ring

theorem faultDifference_sum [Fintype I] (f : I → Ports W d → K) :
    faultDifference x y s (fun z => ∑ j, f j z) = ∑ j, faultDifference x y s (f j) := by
  simp only [faultDifference,mul_sum]
  exact sum_comm

theorem faultDifference_target (K : Type) [Field K] (a b : W)
    (diff : ∀ i, x i ≠ y i) (s : Fin d → Bool) :
    faultDifference x y s (fun z => target K (List.range (d+1)) a b (input a b z)) = 1 := by
  unfold faultDifference
  rw [sum_eq_single ∅]
  · dsimp only
    rw [diagonal_input,ite_eq_left (by funext i; simp [faultCube])]
    simp
  · intro T _ ne
    have off : Off (faultCube x y s T) := by
      intro same
      apply ne
      rw [← faultCube_breaks diff s T]
      simp [breaksAt,same]
    dsimp only
    rw [diagonal_input,ite_eq_right off,mul_zero]
  · simp

theorem forced_interaction [Fintype I]
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, f j z)
    (diff : ∀ i, x i ≠ y i) (s : Fin d → Bool) :
    ∃ j, faultDifference x y s (f j) ≠ 0 ∧ ∀ i : Fin d,
      ∃ T : Finset (Fin d), i ∉ T ∧ f j (faultCube x y s (insert i T)) ≠ f j (faultCube x y s T) := by
  have h := faultDifference_target K a b diff s
  rw [funext eq,faultDifference_sum] at h
  obtain ⟨j,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  refine ⟨j,nz,fun i => ?_⟩
  by_contra! blind
  exact nz (faultDifference_zero i blind)

theorem no_block_gate_sum [Fintype I] (a b : W) (diff : ∀ i, x i ≠ y i)
    (D : I → Finset (Fin d)) (nonempty : ∀ i, (D i).Nonempty) (u : I → K) :
    ¬ ∀ z : Ports W d, target K (List.range (d+1)) a b (input a b z) =
      ∑ i, u i * blockGate K (D i) z := by
  intro eq
  obtain ⟨j,_,active⟩ := forced_interaction (f := fun j z => u j * blockGate K (D j) z)
    eq diff (fun _ => false)
  obtain ⟨i,hi⟩ := nonempty j
  obtain ⟨T,_,ne⟩ := active i
  exact ne (by simp [blockGate,faultCube_breaks diff,insert_subset_iff,hi])

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
