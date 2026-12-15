import DeltaCircuitAlgebraicComplexity.ValiantWireWeightedSigns

/-! A menu need only describe the signed crossings on retained wires.
Unsplit endpoints, reversed cuts and repeated products use no extra slots. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {w q : ℕ}
  {a : I → Ends E Bool} {o : Ends E (Fin w)}

variable {R : Type} [Fintype R]

namespace Digits

/-- The same exchange must work on all retained wires of a product. -/
def Covers (c : R → Ends E Bool) (b : E → ℕ) (a : I → Ends E Bool) : Prop :=
  ∀ i, ∃ j, ∀ t, ∃ r, ∀ e, b e ≠ 0 → signAt (a i) r e = signAt (c j) t e

omit [Fintype E] [Fintype I] [Fintype R] in
theorem covers_of_map (c : R → Ends E Bool) (b : E → ℕ) (f : I → R)
    (same : ∀ i, a i = c (f i)) : Covers c b a := by
  intro i
  exact ⟨f i,fun t => ⟨t,fun _ _ => by rw [same]⟩⟩

theorem profile (c : R → Ends E Bool) (b : E → ℕ) (cover : Covers c b a)
    {p : ℕ} (rich : ∀ j, p ≤ budgetAt b (c j)) :
    ∃ (v : E → ℤ) (rev : I → Bool),
      (∀ e, (v e).natAbs ≤ b e * loadAt c e) ∧
      ∀ i, (p : ℤ) ≤ ∑ e, v e * signAt (a i) (rev i) e := by
  obtain ⟨s,score⟩ := weighted_signs c b
  choose f exchange using cover
  choose rev hit using fun i => exchange i (s (f i))
  refine ⟨fun e => (b e : ℤ) * net c s e,rev,fun e => ?_,fun i => ?_⟩
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (net_bound c s e)
  · refine ((Int.ofNat_le.mpr (rich (f i))).trans (score (f i))).trans_eq ?_
    apply sum_congr rfl
    intro e _
    by_cases h : b e = 0
    · simp [h]
    · rw [hit i e h]

end Digits
open Digits

theorem Realizes.menu_capacity (h : Realizes K a o) (c : R → Ends E Bool)
    (b : E → ℕ) (cover : Covers c b a) (pos : 0 < q)
    (room : ∀ e, q ^ (b e * loadAt c e) ≤ w)
    {p : ℕ} (rich : ∀ j, p ≤ budgetAt b (c j)) :
    q ^ p ≤ Fintype.card I := by
  obtain ⟨v,rev,cap,save⟩ := profile c b cover rich
  exact h.signed_capacity v (fun e => (Nat.pow_le_pow_right pos (cap e)).trans (room e))
    pos rev save

theorem Realizes.shared_width (h : Realizes K a o) (c : R → Ends E Bool)
    (cover : Covers c (fun _ => 1) a) (pos : 0 < q)
    {m L : ℕ} (fit : q ^ L ≤ w) (load : ∀ e, loadAt c e ≤ L)
    (wide : ∀ j, m ≤ crossings (c j)) : q ^ m ≤ Fintype.card I := by
  refine h.menu_capacity c (fun _ => 1) cover pos (fun e => ?_) (fun j => ?_)
  · rw [one_mul]
    exact (Nat.pow_le_pow_right pos (load e)).trans fit
  · simpa only [budgetAt,crossings,card_filter] using wide j

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
