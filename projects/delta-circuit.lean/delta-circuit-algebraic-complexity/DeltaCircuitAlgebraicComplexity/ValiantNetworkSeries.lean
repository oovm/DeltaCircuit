import DeltaCircuitAlgebraicComplexity.ValiantNetworkDecoder

/-! A sum of basis tensors can have a parameter type different from
the local alphabet. Local relabellings act on that sum term by term.
The padded equality table has one term per assignment of edge states. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Terminal

variable {I A B R K : Type} [Field K]

open scoped Classical in
def series (K : Type) [Field K] [Fintype R] (w : R → I → A) : Tensor I A K :=
  fun x => ∑ r, if w r = x then 1 else 0

theorem relabel [Fintype R] [Fintype I] [DecidableEq I] [Fintype A]
    (K : Type) [Field K] (u : R → I → A) (v : R → I → B)
    (f : I → A → B) (h : ∀ r i, f i (u r i) = v r i) :
    Restricts (series K u) (series K v) := by
  classical
  refine ⟨fun i a b => if f i a = b then 1 else 0, ?_⟩
  funext y
  unfold action series
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (u r)]
  · simp only [ite_true, one_mul, h, Fintype.prod_ite_zero, Finset.prod_const_one]
    simp [funext_iff]
  · intro x _ ne
    simp [Ne.symm ne]
  · simp

variable {d : ℕ} {Q : Type}

def copyEdge (d : ℕ) (a : Q) (r : Fin d → Q) : Site d → Q
  | .inl _ => a
  | .inr p => r p.1

theorem copy_iff (a : Q) (r : Fin d → Q) (y : Site d → Q) :
    copyEdge d a r = y ↔ (∀ i, y (.inl i) = a) ∧
      (∀ e, y (.inr (e,false)) = y (.inr (e,true))) ∧ r = fun e => y (.inr (e,false)) := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl, rfl⟩
  · rintro ⟨base, good, rfl⟩
    funext i
    rcases i with i | ⟨e, b⟩
    · exact (base i).symm
    · cases b
      · rfl
      · exact good e

theorem target_series [Fintype Q] (K : Type) [Field K] (d : ℕ) (a : Q) :
    pad a (equality d Q K) = series K (copyEdge d a) := by
  classical
  funext y
  unfold pad series equality
  rw [Fintype.prod_ite_zero]
  simp_rw [copy_iff]
  by_cases base : ∀ i, y (.inl i) = a
  · by_cases good : ∀ e, y (.inr (e,false)) = y (.inr (e,true))
    · simp [base, good]
    · simp [base, good]
  · simp [base]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
