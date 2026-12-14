import DeltaCircuitAlgebraicComplexity.ValiantSweepTwoCuts

/-! Join two pair readings at a common factor. Pointwise reciprocals
are used only for a separated product of cost one, not for a sum. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {Q K : Type} [Field K] {d m n : ℕ} {e c : Side} {f g h : Ports Q d → K}

theorem reciprocal_one {X Y : Type} {F : X → Y → K} (one : Separated F 1) :
    Separated (fun x y => (F x y)⁻¹) 1 := by
  obtain ⟨u,v,eq⟩ := one_product one
  simpa only [eq,mul_inv] using Separated.single (fun x => (u x)⁻¹) (fun y => (v y)⁻¹)

theorem shared_factor (one : Separated (fun x y => f (join c x y)) 1)
    (left : ¬ Expensive (f * g) c n) (right : ¬ Expensive (f * h) c n) :
    ¬ Expensive (f * g * h) c (n*n) := by
  unfold Expensive at left right
  push Not at left right
  obtain ⟨r,hr,lr⟩ := left
  obtain ⟨s,hs,ls⟩ := right
  have cost := (hr.mul hs).mul (reciprocal_one one)
  rw [mul_one] at cost
  have eq (z) : (f * g) z * (f * h) z * (f z)⁻¹ = (f * g * h) z := by
    simp only [Pi.mul_apply]
    by_cases hz : f z = 0
    · simp [hz]
    calc
      _ = f z * g z * h z * (f z * (f z)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hz,mul_one]
  simp only [eq] at cost
  exact fun high => (Nat.mul_le_mul lr ls).not_gt (high _ cost)

theorem shared_factor_wrong (one : Separated (fun x y => f (join c x y)) 1)
    (left : ¬ Expensive (f * g) c n) (right : ¬ Expensive (wrongPart (f * h)) c n) :
    ¬ Expensive (wrongPart (f * g * h)) c (n*n) := by
  have mask (u : Ports Q d → K) : wrongPart (u * h) = u * wrongPart h := by
    funext z
    by_cases bad : Off z <;> simp [wrongPart,bad]
  rw [mask] at right ⊢
  exact shared_factor one left right

theorem triple_conflict [Fintype Q] (a : Q) (root : c 0 = true)
    (large : m ≤ (boundary c d).card) (wide : m ≤ (boundary e d).card)
    (one : Separated (fun x y => f (join c x y)) 1)
    (mid : Separated (fun x y => g (join e x y)) 1)
    (fg : ¬ Expensive (f * g) c n) (gf : ¬ Expensive (g * f) e n)
    (gh : ¬ Expensive (g * h) e n) (fh : ¬ Expensive (wrongPart (f * h)) c n) :
    ¬ Thick (f * g * h) m (twoCost (n*n) (n*n)) := by
  have full := shared_factor mid gf gh
  rw [mul_comm g f] at full
  exact fun many => shared_factor_wrong one fg fh (across_forces_wrong a root large wide many full)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
