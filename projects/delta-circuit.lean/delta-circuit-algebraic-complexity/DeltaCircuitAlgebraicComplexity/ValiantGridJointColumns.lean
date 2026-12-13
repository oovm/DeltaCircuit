import DeltaCircuitAlgebraicComplexity.ValiantGridPrefixTest
import DeltaCircuit.JointResponse

/-! One joint suffix functional isolates any prescribed summand. If the
required vector is outside the joint column span, a separating functional
produces different tests for different summands and deletes one of them. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k r : ℕ} {K A B : Type} [Field K] [Fintype A] [Fintype B]
  {p q L : ℝ} {f : Fin k → Tensor (Arena d) (A × B) K}

def jointColumn (f : Fin k → Tensor (Arena d) (A × B) K) (b : Arena d → B)
    (i : Fin k) := columnAt (f i) b

def Isolates (f : Fin k → Tensor (Arena d) (A × B) K) (x : Tensor (Arena d) A K) :=
  ∀ j, Pi.single j x ∈ Submodule.span K (Set.range (jointColumn f))

omit [Fintype A] [Fintype B] in
theorem joint_column_total {x : Tensor (Arena d) A K} {y : Tensor (Arena d) B K}
    (sum : (∑ i, f i) = tensor x y) (b : Arena d → B) :
    (∑ i, jointColumn f b i) = y b • x := by
  funext a
  have eq := congrFun sum (fun i => (a i,b i))
  rw [Finset.sum_apply] at eq ⊢
  exact eq.trans (mul_comm _ _)

omit [Fintype A] [Fintype B] in
theorem separate_probes {x : Tensor (Arena d) A K} {y : Tensor (Arena d) B K}
    (sum : (∑ i, f i) = tensor x y) (bad : ¬ Isolates f x) :
    ∃ (j : Fin k) (v : Fin k → Module.Dual K (Tensor (Arena d) A K)),
      v j = 0 ∧ (∑ i, prefixTest (v i) (f i)) = y := by
  classical
  unfold Isolates at bad
  push Not at bad
  obtain ⟨j,out⟩ := bad
  obtain ⟨v,z,ok⟩ := JointResponse.delete_of_not_reads (joint_column_total sum)
    (j := j) out
  refine ⟨j,v,z,?_⟩
  funext b
  rw [Finset.sum_apply]
  exact ok b

omit [Fintype A] [Fintype B] in
theorem Isolates.forced {x : Tensor (Arena d) A K} {y : Tensor (Arena d) B K}
    (h : Isolates f x) (sum : (∑ i, f i) = tensor x y) (ne : x ≠ 0)
    (v : Fin k → Module.Dual K (Tensor (Arena d) A K))
    (same : (∑ i, prefixTest (v i) (f i)) = y) (j : Fin k) : v j x = 1 := by
  apply JointResponse.Reads.forced (h j) (joint_column_total sum) v _ ne
  intro b
  have eq := congrFun same b
  rw [Finset.sum_apply] at eq
  exact eq

theorem joint_isolation {x : Tensor (Arena d) A K} {y : Tensor (Arena d) B K}
    (sum : (∑ i, f i) = tensor x y) (within : ∀ i, Within 1 p (f i))
    (bit : Single 1 (allBit d K) q) (site : Arena d)
    (count : Fintype.card (Arena d → A) ≤ 2^r) (pay : q^r*p ≤ L)
    (few : ∀ j < k, ¬ Capped d K 1 B L y j) : Isolates f x := by
  classical
  by_contra bad
  obtain ⟨j,v,hj,eq⟩ := separate_probes sum bad
  let g := fun i => prefixTest (v i) (f i)
  have gz : g j = 0 := by
    unfold g
    rw [hj]
    rfl
  have sub := within_sum (f := g) (fun i => (within i).prefixTest bit site count (v i))
    pay (Finset.univ.erase j)
  apply few (Finset.univ.erase j).card (by
    simpa using Finset.card_erase_lt_of_mem (Finset.mem_univ j))
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ j),gz,sub_zero,show ∑ i, g i = y from eq] at sub
  exact sub

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
