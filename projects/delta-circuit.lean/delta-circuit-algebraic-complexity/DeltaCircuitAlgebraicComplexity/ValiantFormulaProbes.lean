import DeltaCircuitAlgebraicComplexity.ValiantBudget
import DeltaCircuitAlgebraicComplexity.ValiantProbeSpace

/-! Disjoint sets of variables select probes. The other variables can
carry an arbitrary common jet in each bank, at no charge to that bank.
All banks are run on the same formula. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.ProbeSpace
open MvPolynomial Finset
open scoped Classical

variable {K I J G σ : Type} [Field K] [Fintype I] [Nonempty I] [Fintype G]

def score (u : G → σ → Profile K I J) (p : MvPolynomial σ K) : ℕ :=
  ∑ g, charge (aeval (u g) p)

omit [Fintype I] [Nonempty I] [Fintype G] in
def Selects (u : G → σ → Profile K I J) : Prop :=
  ∀ z, ∃ g, (∃ v, ∀ i, (u g z i).snd = v) ∧ ∀ h, h ≠ g → Flat (u h z)

omit [Nonempty I] in
theorem leaf_score {u : G → σ → Profile K I J} (sel : Selects u)
    {p : MvPolynomial σ K} (atom : Atom p) : score u p ≤ 2 := by
  unfold score
  rcases atom with ⟨c,rfl⟩ | ⟨z,rfl⟩
  · have free (g : G) : Flat (aeval (u g) (C c)) := by
      rw [aeval_C]
      exact ⟨algebraMap K (Jet K J) c,fun _ => rfl⟩
    rw [sum_eq_zero (fun g _ => (free g).free)]
    exact Nat.zero_le _
  · obtain ⟨g,localJet,other⟩ := sel z
    simp only [aeval_X]
    rw [sum_eq_single_of_mem g (mem_univ _)
      (fun h _ ne => (other h ne).free)]
    exact scalar_leaf _ localJet

/-- No conditions on the intermediate polynomials or their cancellations. -/
theorem tree_score {u : G → σ → Profile K I J} (sel : Selects u)
    {p : MvPolynomial σ K} {s : ℕ} (tree : Tree p s) : score u p ≤ 2*(s+1) := by
  induction tree with
  | leaf atom => exact leaf_score sel atom
  | @add p q a b _ _ l r =>
    have le : score u (p+q) ≤ score u p + score u q := by
      unfold score
      rw [← sum_add_distrib]
      exact sum_le_sum fun g _ => by rw [map_add]; exact charge_add _ _
    omega
  | @sub p q a b _ _ l r =>
    have le : score u (p-q) ≤ score u p + score u q := by
      unfold score
      rw [← sum_add_distrib]
      exact sum_le_sum fun g _ => by rw [map_sub]; exact charge_sub _ _
    omega
  | @mul p q a b _ _ l r =>
    have le : score u (p*q) ≤ score u p + score u q := by
      unfold score
      rw [← sum_add_distrib]
      exact sum_le_sum fun g _ => by rw [map_mul]; exact charge_mul _ _
    omega

theorem formula_score {u : G → σ → Profile K I J} (sel : Selects u)
    {p : MvPolynomial σ K} {s : ℕ} (small : Formula p s) : score u p ≤ 2*(s+1) := by
  obtain ⟨_,tree,le⟩ := small
  exact (tree_score sel tree).trans (by omega)

theorem diagonal_bound [Nontrivial I] [DecidableEq I]
    {u : G → σ → Profile K I I} (sel : Selects u)
    {p : MvPolynomial σ K} {s : ℕ} (small : Formula p s)
    (diag : ∀ g i, (aeval (u g) p i).snd = Pi.single i 1) :
    Fintype.card G * Fintype.card I ≤ 2*(s+1) := by
  have h := formula_score sel small
  unfold score at h
  simpa only [fun g => charge_diagonal _ (diag g),sum_const,card_univ,smul_eq_mul] using h

end DeltaCircuit.AlgebraicComplexity.Valiant.ProbeSpace
