import DeltaCircuitAlgebraicComplexity.ValiantWireDigitPacking

/-! Use the same signed integer weight on a wire in all native cuts.
Coordinate reversal acts on the two ends; the cut sign exchanges factors. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {w q : ℕ}
  {a : I → Ends E Bool} {o : Ends E (Fin w)}

namespace Digits

omit [Fintype E] in
theorem reverse_at (c : Ends E Bool) (b : Bool) (e : E) :
    signAt c (!b) e = -signAt c b e := by
  cases b <;> cases h : c.1 e <;> cases k : c.2 e <;> simp [signAt,h,k]

omit [Fintype E] in
theorem abs_at (c : Ends E Bool) (b : Bool) (e : E) :
    |signAt c b e| = if c.1 e ≠ c.2 e then 1 else 0 := by
  cases b <;> cases h : c.1 e <;> cases k : c.2 e <;> simp [signAt,h,k]

omit [Fintype E] in
theorem square_at (c : Ends E Bool) (b : Bool) (e : E) :
    (signAt c b e)^2 = if c.1 e ≠ c.2 e then 1 else 0 := by
  cases b <;> cases h : c.1 e <;> cases k : c.2 e <;> simp [signAt,h,k]

omit [Fintype E] in
theorem signed_at (c : Ends E Bool) (b : Bool) (e : E) (v : E → ℤ) :
    ((v e).natAbs : ℤ) * signAt (orient (fun j => decide (v j < 0)) c) b e =
      v e * signAt c b e := by
  by_cases h : v e < 0
  · have mag : ((v e).natAbs : ℤ) = -v e := by omega
    cases b <;> cases l : c.1 e <;> cases r : c.2 e <;> simp [mag,signAt,orient,h,l,r]
  · have mag : ((v e).natAbs : ℤ) = v e := by omega
    simp [mag,signAt,orient,h]

end Digits

theorem Realizes.signed_capacity (h : Realizes K a o) (v : E → ℤ)
    (room : ∀ e, q ^ (v e).natAbs ≤ w) (pos : 0 < q) (rev : I → Bool)
    {p : ℕ} (save : ∀ i, (p : ℤ) ≤ ∑ e, v e * signAt (a i) (rev i) e) :
    q ^ p ≤ Fintype.card I := by
  apply h.digit_saving (fun e => (v e).natAbs) room pos (fun e => decide (v e < 0)) rev
  intro i
  simpa only [Digits.signed_at] using save i

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
