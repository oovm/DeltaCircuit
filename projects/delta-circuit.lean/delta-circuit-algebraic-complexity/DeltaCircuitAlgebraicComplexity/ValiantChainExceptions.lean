import DeltaCircuitAlgebraicComplexity.ValiantChainExcess
import DeltaCircuitAlgebraicComplexity.ValiantBlockExceptions

/-! A fixed number of exceptional slots per output monomial is allowed,
including missing slots and unlimited multiplicity in a repeated slot.
No choice of a common set of slots is imposed on the formula. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain
open MvPolynomial BlockRead
open scoped Classical

variable {K : Type} [Field K] {n k s : ℕ}

def Near (k : ℕ) (p : MvPolynomial (Vars n) K) : Prop :=
  Almost k p ∧ ∀ z, eval (BlockRead.unit z) p = if wires z (slots n) 0 0 then 1 else 0

theorem near_target (K : Type) [Field K] (n k : ℕ) : Near k (squareEntry K n) := by
  obtain ⟨cap,zero,read⟩ := passes_square K n
  exact ⟨exact_almost (by simpa using cap) zero k,read⟩

theorem near_recover {p : MvPolynomial (Vars n) K} (small : Formula p s) (ok : Near k p) :
    Formula (squareEntry K n) ((s+2)*(((n+1)^2+1)*(n+3))^k) := by
  obtain ⟨cap,zero,read⟩ := passes_square K n
  have result := almost_restore small ok.1 (q := squareEntry K n) (by simpa using cap) zero
    (fun z => (ok.2 z).trans (read z).symm)
  simpa [pow_two] using result

theorem strict_iff_near (K : Type) [Field K] (k : ℕ) :
    VF K ⊂ VBP K ↔ ∀ a d : ℕ, ∃ n, ∀ p : MvPolynomial (Vars n) K,
      Formula p (a*(n+1)^d) → ¬ Near k p := by
  rw [separation_iff]
  constructor
  · intro hard a d
    by_contra! fits
    apply hard
    obtain ⟨b,j,le⟩ := repair_bounded k
      (show Bounded (fun n => a*(n+1)^d) from ⟨a,d,fun _ => le_rfl⟩)
    refine ⟨(family_in_vbp K).1,b,j,fun n => ?_⟩
    obtain ⟨p,h,ok⟩ := fits n
    obtain ⟨r,tr,c⟩ := near_recover h ok
    exact ⟨r,tr,c.trans (le n)⟩
  · rintro fail ⟨_,a,d,h⟩
    obtain ⟨n,bad⟩ := fail a d
    exact bad _ (h n) (near_target K n k)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain
