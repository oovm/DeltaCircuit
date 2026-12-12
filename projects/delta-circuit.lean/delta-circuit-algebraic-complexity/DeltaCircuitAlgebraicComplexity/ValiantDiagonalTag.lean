import DeltaCircuitAlgebraicComplexity.ValiantNetworkOrigin

/-! Diagonals double by adjoining a tag. A change of finite alphabet
is realized by local basis relabellings in both directions. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Terminal

variable {d : ℕ} {Q R : Type} [Fintype Q] [Fintype R]

theorem diagonal_unit (K : Type) [Field K] (d : ℕ) :
    diagonal K d Unit = fun _ => 1 := by
  funext x
  unfold diagonal series
  rw [Fintype.sum_unique]
  exact ite_eq_left (Subsingleton.elim _ _)

theorem diagonal_ne (K : Type) [Field K] (hd : 0 < d) (a : Q) :
    diagonal K d Q ≠ 0 := by
  classical
  intro h
  have e := congrFun h (fun _ => a)
  unfold diagonal series at e
  rw [Finset.sum_eq_single a] at e
  · simp at e
  · intro r _ hr
    exact ite_eq_right (fun eq => hr (congrFun eq (⟨0,hd⟩,false)))
  · simp

theorem diagonal_tag (K : Type) [Field K] (d : ℕ) (Q : Type) [Fintype Q] :
    diagonal K d (Bool × Q) = tagged (diagonal K d Q) (diagonal K d Q) := by
  classical
  funext x
  have step (b : Bool) :
      (∑ r : Q, @ite K ((fun _ : Port d => (b,r)) = x) (Classical.propDecidable _) 1 0) =
        block b (diagonal K d Q) x := by
    have eq (r : Q) : (fun _ : Port d => (b,r)) = x ↔
        (fun i => (x i).1) = (fun _ => b) ∧
        (fun _ => r) = (fun i => (x i).2) := by
      simp only [funext_iff, Prod.ext_iff, forall_and, eq_comm (a := b)]
    unfold block diagonal series
    by_cases h : (fun i => (x i).1) = (fun _ => b)
    · rw [ite_eq_left h]
      exact Finset.sum_congr rfl fun r _ => by simp [eq r, h]
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun r _ => by simp [eq r, h]
  unfold diagonal series
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  exact congrArg₂ (· + ·) (step false) (step true)

theorem diagonal_change (K : Type) [Field K] (d : ℕ) (e : Q ≃ R) :
    Restricts (diagonal K d Q) (diagonal K d R) := by
  classical
  have same : diagonal K d R = series K (fun q (_ : Port d) => e q) := by
    funext y
    unfold diagonal series
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  rw [same]
  exact relabel K (fun q _ => q) (fun q _ => e q) (fun _ => e) (fun _ _ => rfl)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
