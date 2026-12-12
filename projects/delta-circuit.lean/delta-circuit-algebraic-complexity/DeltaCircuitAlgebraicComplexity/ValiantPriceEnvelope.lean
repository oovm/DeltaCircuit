import DeltaCircuitAlgebraicComplexity.ValiantPriceDerivation

/-! The infimum over finite derivations is the greatest feasible
evaluation. Normalization fails exactly when a finite tree undercuts it. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Pricing
open Set
variable {X : Type*} {R : Set (Rule X)} {x e : X} {r : ℝ}

def envelope (R : Set (Rule X)) (a : X) : ℝ := sInf {t | Derives R a t}

def Total (R : Set (Rule X)) := ∀ a, ∃ t, Derives R a t
def Safe (R : Set (Rule X)) (e : X) := ∀ t, Derives R e t → 1 ≤ t

theorem Derives.upper (p : Derives R x r) : envelope R x ≤ r :=
  csInf_le ⟨0, fun _ h => Derives.nonneg h⟩ p

theorem Total.lower (ht : Total R) (h : ∀ t, Derives R x t → r ≤ t) :
    r ≤ envelope R x :=
  le_csInf (ht x) h

theorem Total.nonneg (ht : Total R) (a : X) : 0 ≤ envelope R a :=
  ht.lower fun _ p => p.nonneg

theorem Total.satisfies (ht : Total R) : ∀ q ∈ R, Rule.holds (envelope R) q := by
  rintro (⟨a,b,hb⟩ | ⟨a,b,k,hk⟩ | ⟨a,b,c⟩) m
  · exact (Derives.bound m).upper
  · change envelope R b ≤ k * envelope R a
    rw [mul_comm, ← div_le_iff₀ hk]
    exact ht.lower fun _ p => (div_le_iff₀ hk).mpr
      ((Derives.scale m p).upper.trans_eq (mul_comm _ _))
  · change envelope R c ≤ envelope R a + envelope R b
    rw [← sub_le_iff_le_add]
    apply ht.lower
    intro t p
    rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
    exact ht.lower fun _ q => (sub_le_iff_le_add.mpr
      ((Derives.add m p q).upper.trans_eq (add_comm _ _)))

theorem Total.greatest (ht : Total R) {v : X → ℝ} (h : ∀ q ∈ R, Rule.holds v q) :
    v ≤ envelope R :=
  fun _ => ht.lower fun _ p => p.sound h

def FiniteTests (R : Set (Rule X)) (e : X) :=
  ∀ u : Finset (Rule X), (↑u : Set (Rule X)) ⊆ R →
    ∃ v : X → ℝ, v e = 1 ∧ ∀ q ∈ u, Rule.holds v q

theorem FiniteTests.safe (h : FiniteTests R e) : Safe R e := by
  intro t p
  obtain ⟨u,hu,pu⟩ := p.finite
  obtain ⟨v,hv,hq⟩ := h u hu
  exact hv.ge.trans (pu.sound hq)

theorem Safe.solution (h : Safe R e) (ht : Total R) (unit : Derives R e 1) :
    envelope R e = 1 ∧ ∀ q ∈ R, Rule.holds (envelope R) q :=
  ⟨le_antisymm unit.upper (ht.lower h), ht.satisfies⟩

theorem finite_iff_safe (ht : Total R) (unit : Derives R e 1) :
    FiniteTests R e ↔ Safe R e := by
  refine ⟨FiniteTests.safe, fun h u hu => ?_⟩
  obtain ⟨he,hq⟩ := h.solution ht unit
  exact ⟨envelope R,he,fun _ m => hq _ (hu m)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Pricing
