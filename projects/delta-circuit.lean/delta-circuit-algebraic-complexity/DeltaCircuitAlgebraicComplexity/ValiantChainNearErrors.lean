import DeltaCircuitAlgebraicComplexity.ValiantChainExceptions
import DeltaCircuitAlgebraicComplexity.ValiantBlockMistakes

/-! Allow both per-monomial slot exceptions and errors on complete edge
sequences. Both the missed sequences and the exceptional slots may depend
on the candidate. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain
open MvPolynomial BlockRead LowDegree
open scoped Classical

variable {K : Type} [Field K] {n s k e : ℕ}

def pathValue (K : Type) [Field K] (n : ℕ)
    (z : Option (Fin (n+1)) → Fin (n+1) × Fin (n+1)) : K :=
  if wires z (slots n) 0 0 then 1 else 0

def wrong (p : MvPolynomial (Vars n) K) := mistakes p (pathValue K n)

theorem near_error_repair {p : MvPolynomial (Vars n) K} (small : Formula p s)
    (slots_ok : Almost k p) (few : (wrong p).card ≤ e) :
    Formula (squareEntry K n) ((s+e*(n+3)+1+2)*(((n+1)^2+1)*(n+3))^k) := by
  have bound : Formula (p + patch p (pathValue K n)) (s+e*(n+3)+1) := by
    simpa using patch_cost small (pathValue K n) few
  exact near_recover bound (k := k) ⟨patch_almost slots_ok _,patch_read p _⟩

theorem strict_iff_near_errors (K : Type) [Field K] (k : ℕ) :
    VF K ⊂ VBP K ↔
      ∀ u v : ℕ → ℕ, Bounded u → Bounded v → ∃ n, ∀ p : MvPolynomial (Vars n) K,
        Formula p (u n) → Almost k p → v n < (wrong p).card := by
  rw [separation_iff]
  constructor
  · intro hard u v hu hv
    by_contra! fits
    apply hard
    have len : Bounded (fun n => n+3) :=
      ⟨3,1,fun n => by change n+3 ≤ 3*(n+1)^1; rw [pow_one]; omega⟩
    obtain ⟨a,d,bound⟩ := repair_bounded k
      (bounded_add (bounded_add hu (bounded_mul hv len)) (constant 1))
    refine ⟨(family_in_vbp K).1,a,d,fun n => ?_⟩
    obtain ⟨p,c,slots_ok,few⟩ := fits n
    obtain ⟨j,tr,le⟩ := near_error_repair c slots_ok few
    exact ⟨j,tr,le.trans (bound n)⟩
  · rintro fail ⟨_,a,d,h⟩
    obtain ⟨n,bad⟩ := fail _ _ (show Bounded (fun n => a*(n+1)^d) from
      ⟨a,d,fun _ => le_rfl⟩) (constant 0)
    obtain ⟨almost,ok⟩ := near_target K n k
    have empty : wrong (squareEntry K n) = ∅ := by
      ext z
      simp [wrong,mistakes,pathValue,ok]
    have pos := bad (squareEntry K n) (h n) almost
    simp [empty] at pos

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain
