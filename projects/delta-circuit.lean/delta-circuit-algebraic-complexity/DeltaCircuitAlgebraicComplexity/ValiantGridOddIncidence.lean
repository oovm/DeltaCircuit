import DeltaCircuitAlgebraicComplexity.ValiantGridOrientationEquations

/-! A finite obstruction has even degree at every summand and axis,
but an odd number of positive labels. This test is exact. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open scoped Classical
variable {d : ℕ} {I E : Type} [Fintype I] {g : I → Arena d → ℝ} {u : I → ℝ}

def EvenFibers (s : Finset E) (v : E → I) : Prop :=
  ∀ i, (s.filter fun e => v e = i).card % 2 = 0

theorem even_fibers_iff (s : Finset E) (v : E → I) :
    EvenFibers s v ↔ ∀ x : I → ZMod 2, ∑ e ∈ s, x (v e) = 0 := by
  have cast (n : ℕ) : (n : ZMod 2) = 0 ↔ n % 2 = 0 := by
    rw [ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro a x
    have eq (e : E) : x (v e) = ∑ i, if v e = i then x i else 0 := by simp
    simp_rw [eq]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp_rw [← Finset.sum_filter]
    rw [Finset.sum_const,nsmul_eq_mul,(cast _).mpr (a i),zero_mul]
  · intro a i
    have eq := a (fun j => if j = i then 1 else 0)
    rw [Finset.sum_boole] at eq
    exact (cast _).mp eq

def OddIncidence (g : I → Arena d → ℝ) (u : I → ℝ) : Prop :=
  ∃ s : Finset (Incidence g u), EvenFibers s (fun e => e.val.1) ∧
    EvenFibers s (fun e => e.val.2.1) ∧ (s.filter fun e => e.val.2.2 = true).card % 2 = 1

theorem parity_rows (s : Finset (Incidence g u)) :
    (∀ x, ∑ e ∈ s, incidenceMap g u x e = 0) ↔
      EvenFibers s (fun e => e.val.1) ∧ EvenFibers s (fun e => e.val.2.1) := by
  rw [even_fibers_iff,even_fibers_iff]
  constructor
  · intro a
    constructor
    · intro x
      simpa [incidenceMap] using a (Sum.elim x (fun _ => 0))
    · intro x
      simpa [incidenceMap] using a (Sum.elim (fun _ => 0) x)
  · rintro ⟨l,r⟩ x
    change ∑ e ∈ s, (x (.inl e.val.1) + x (.inr e.val.2.1)) = 0
    rw [Finset.sum_add_distrib,l (fun i => x (.inl i)),r (fun i => x (.inr i)),add_zero]

omit [Fintype I] in
theorem parity_signs (s : Finset (Incidence g u)) :
    (∑ e ∈ s, faceLabels g u e) = 1 ↔ (s.filter fun e => e.val.2.2 = true).card % 2 = 1 := by
  unfold faceLabels faceBit
  rw [Finset.sum_boole,← (ZMod.val_injective 2).eq_iff,ZMod.val_natCast,ZMod.val_one_eq_one_mod]

theorem odd_iff_incompatible (g : I → Arena d → ℝ) (u : I → ℝ) :
    OddIncidence g u ↔ ¬∃ σ, ∀ i, Compatible σ (g i) (u i) := by
  rw [joint_iff_equations,binary_inconsistent_iff]
  unfold OddIncidence
  exact exists_congr fun s => by rw [parity_rows,parity_signs,and_assoc]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
