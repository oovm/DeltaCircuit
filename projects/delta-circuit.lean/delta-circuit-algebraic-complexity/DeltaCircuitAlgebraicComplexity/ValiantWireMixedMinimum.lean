import DeltaCircuitAlgebraicComplexity.ValiantWirePolarity
import DeltaCircuitAlgebraicComplexity.ValiantWireDenseTrace

/-! Keep the mixed row, all its strict reorientations, and the load
witness in a single minimum over the algebraic closure. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w b : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

open Digits

def RigidAt (o : Input E w) (a : I → Ends E Bool) (u v : I → Table E K w) (i : I) : Prop :=
  ∀ J : Finset E, J.Nonempty → J ⊆ backwards (a i) →
  ∀ S : Finset I, i ∈ S → (∀ j ∈ S, a j = a i) → ∀ side : I → Bool,
    (∀ G ∈ outside S o a u v side, S.card < cutRank (straight (a i) J) (agree K - G)) ∧
    ∀ f : Table E K w, ∃ φ : Table E K w →ₗ[K] K,
      outside S o a u v side ≤ LinearMap.ker φ ∧
      (∀ g, φ (piece (straight (a i) J) o f g) = 0) ∧
      (∀ l j : ↥S, φ (piece (a i) o (u l) (v j)) = if l = j then 1 else 0) ∧
      φ (agree K) = (S.card : K)

theorem Preferred.rigid [IsAlgClosed K] (h : Preferred penalty m o a u v) (i : I) :
    RigidAt o a u v i := by
  intro J ne sub S hi same side
  have less : penalty (straight (a i) J) < penalty (a i) := by
    have eq := straight_gain _ J sub
    have pos := card_pos.mpr ne
    omega
  have wd : m ≤ crossings (straight (a i) J) := by
    rw [straight_width]; exact h.wide i
  refine ⟨fun G mem => h.strict_residual S side mem _ wd ?_,
    h.slot_test S _ _ (h.wide i) wd same less side⟩
  have eq : (∑ j ∈ S, penalty (a j)) = S.card * penalty (a i) := by
    simp only [sum_congr rfl (fun j hj => congrArg penalty (same j hj)),sum_const,smul_eq_mul]
  rw [eq]
  exact Nat.mul_lt_mul_of_pos_left less (card_pos.mpr ⟨i,hi⟩)

variable {k p : ℕ}

def MixedMinimum (K E : Type) [Field K] [Fintype E] (m w p : ℕ) (o : Input E w) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → Ends E Bool) (u v : I → Table E K w),
    Fintype.card I < w^p ∧ Preferred penalty m o a u v ∧
    (∃ j, budgetAt (reciprocalWeight a) (a j) ≤ denominator E * p ∧
      ∀ r, crossings (a j) ≤ r*p + crowded r a j) ∧
    ∃ i, crossings (a i) < 2 * penalty (a i) + p ∧
      2 * penalty (a i) < crossings (a i) + p ∧
      0 < penalty (a i) ∧ RigidAt o a u v i

theorem mixed_minimum [IsAlgClosed K] (room : Room E w p) (pos : 0 < w) (width : p ≤ m)
    (small : b < w^p) (sum : WireSum K E m w b) (o : Input E w) :
    MixedMinimum K E m w p o := by
  obtain ⟨J,fJ,c,U,V,le,opt⟩ := choose_preferred sum o penalty
  have h : Realizes K c o := ⟨U,V,opt.total⟩
  obtain ⟨j,share⟩ := h.reciprocal_row room (le.trans_lt small)
  obtain ⟨i,left,right⟩ := mixed_cut h pos (le.trans_lt small)
  have wide := opt.wide i
  exact ⟨J,fJ,c,U,V,le.trans_lt small,opt,⟨j,share,all_levels share⟩,
    i,left,right,by omega,opt.rigid i⟩

theorem mixed_first_two (K : Type) [Field K]
    (hard : ∀ N : ℕ, ∃ k ≥ N, ∃ m w t, FitsBoth k m w t ∧
      Room (Fin (wireCount m)) w (8*k+1) ∧
      ∃ o : Input (Fin (wireCount m)) w,
        ¬ MixedMinimum (AlgebraicClosure K) (Fin (wireCount m)) m w (8*k+1) o) :
    VF K ⊂ VBP K ∧ VBP K ⊂ VP K := by
  apply FiniteObstructions.first_two
  intro N
  obtain ⟨k,hk,m,w,t,fit,room,o,no⟩ := hard N
  refine ⟨k,hk,m,w,t,fit,?_⟩
  rintro ⟨b,small,sum⟩
  exact no (mixed_minimum room ((Nat.zero_le _).trans_lt fit.tall) fit.large small
    (transfer (algebraMap K (AlgebraicClosure K)) sum o) o)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
