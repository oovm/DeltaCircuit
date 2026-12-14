import DeltaCircuitAlgebraicComplexity.ValiantBlockRepairCost
import DeltaCircuitAlgebraicComplexity.ValiantChainBlockRead
import DeltaCircuitAlgebraicComplexity.ValiantHardLayer

/-! A fixed additive allowance in the output degree does not change the
strictness criterion. Different monomials may overuse different slots. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain
open MvPolynomial LowDegree
open scoped Classical

variable {K : Type} [Field K] {n k s : ℕ}

def Slack (k : ℕ) (p : MvPolynomial (Vars n) K) : Prop :=
  p.totalDegree ≤ n+2+k ∧
  (∀ i, BlockRead.erase i p = 0) ∧
  ∀ z, eval (BlockRead.unit z) p = if wires z (slots n) 0 0 then 1 else 0

theorem restore_chain {p : MvPolynomial (Vars n) K} (small : Formula p s) (ok : Slack k p) :
    Formula (squareEntry K n) ((s+2)*(((n+1)^2+1)*(n+3))^k) := by
  obtain ⟨cap,zero,h⟩ := ok
  obtain ⟨target,zero',e⟩ := passes_square K n
  have result := BlockRead.restore_formula (k := k) small (by simpa using cap) zero
    (q := squareEntry K n) (by simpa using target) zero' (fun z => (h z).trans (e z).symm)
  simpa [pow_two] using result

theorem repair_bounded (k : ℕ) {u : ℕ → ℕ} (hu : Bounded u) :
    Bounded (fun n => (u n+2)*(((n+1)^2+1)*(n+3))^k) := by
  have step := bounded_mul (bounded_add (show Bounded (fun n => (n+1)^2) from
    ⟨1,2,fun _ => by simp⟩) (constant 1)) (show Bounded (fun n => n+3) from
      ⟨3,1,fun n => by change n+3 ≤ 3*(n+1)^1; rw [pow_one]; omega⟩)
  apply bounded_mul (bounded_add hu (constant 2))
  induction k with
  | zero => simpa only [pow_zero] using constant 1
  | succ k ih =>
    simp only [pow_succ]
    exact bounded_mul ih step

theorem strict_iff_slack (K : Type) [Field K] (k : ℕ) :
    VF K ⊂ VBP K ↔ ∀ a d : ℕ, ∃ n, ∀ p : MvPolynomial (Vars n) K,
      Formula p (a*(n+1)^d) → ¬ Slack k p := by
  rw [separation_iff]
  constructor
  · intro hard a d
    by_contra! fits
    apply hard
    obtain ⟨b,j,le⟩ := repair_bounded k
      (show Bounded (fun n => a*(n+1)^d) from ⟨a,d,fun _ => le_rfl⟩)
    refine ⟨(family_in_vbp K).1,b,j,fun n => ?_⟩
    obtain ⟨p,h,ok⟩ := fits n
    obtain ⟨r,tr,c⟩ := restore_chain h ok
    exact ⟨r,tr,c.trans (le n)⟩
  · rintro fail ⟨_,a,d,h⟩
    obtain ⟨n,bad⟩ := fail a d
    obtain ⟨cap,rest⟩ := passes_square K n
    exact bad _ (h n) ⟨cap.trans (Nat.le_add_right _ k),rest⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain
