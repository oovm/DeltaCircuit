import DeltaCircuitAlgebraicComplexity.ValiantGridCompile
import DeltaCircuitAlgebraicComplexity.ValiantGridLocalFormula
import DeltaCircuitAlgebraicComplexity.NisanVBP

/-! Both classes answer exactly the same records. The larger class may
reuse variables. Its witnessing polynomial need not coincide with the
grid partition polynomial on inputs outside this promise. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
open MvPolynomial LowDegree

abbrev Tasks (K : Type) := ∀ n, Record n → K

variable {K : Type} [Field K]

def RunsAt {n : ℕ} (f : Record n → K) (r : ℕ) : Prop :=
  ∃ (w : Steps n (Fin r) K) (order : List (Vertex n)) (a b : Fin r),
    order.Nodup ∧ order.length = (n+1)^2 ∧ ∀ z, scan w order z a b = f z

def Scans (K : Type) [Field K] : Set (Tasks K) :=
  {f | ∃ r, Bounded r ∧ ∀ n, RunsAt (f n) (r n)}

def BranchAnswers (K : Type) [Field K] : Set (Tasks K) :=
  {f | ∃ u, Bounded u ∧ ∀ n, ∃ p : Poly n K,
    Computes .branch p (u n) ∧ ∀ z, eval (light K z) p = f n z}

theorem scan_subset : Scans K ⊆ BranchAnswers K := by
  rintro f ⟨r,hr,run⟩
  have len : Bounded (fun n => (n+1)^2) := ⟨1,2,fun n => by simp⟩
  refine ⟨_,bounded_mul len (bounded_mul hr (bounded_mul hr (constant 48))),fun n => ?_⟩
  obtain ⟨w,l,a,b,_,hl,ok⟩ := run n
  refine ⟨compiled w b l a,?_,fun z => (compiled_read w b l z a).trans (ok z)⟩
  simpa only [hl,Fintype.card_fin] using compiled_cost w b l a

def legality (K : Type) [Field K] : Tasks K := fun _ => test K

theorem legal_branch (K : Type) [Field K] : legality K ∈ BranchAnswers K := by
  refine ⟨fun n => 2*(2753*(n+1)^2)+1,⟨5507,2,fun n => ?_⟩,
    fun n => ⟨localCheck K n,(local_cost K n).toBranch,local_read K⟩⟩
  change 2*(2753*(n+1)^2)+1 ≤ 5507*(n+1)^2
  have : 0 < (n+1)^2 := by positivity
  omega

theorem legal_hard (K : Type) [Field K] : legality K ∉ Scans K := by
  rintro ⟨r,⟨a,k,h⟩,run⟩
  obtain ⟨n,gap⟩ := Nisan.exponential_gap (a+1) k
  have hn : 2 ≤ n := by
    have one := Nat.one_le_pow k (n+1) (Nat.succ_pos _)
    have le : 1 ≤ (a+1)*(n+1)^k := Nat.mul_pos (Nat.succ_pos _) one
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ 1 by omega)
    omega
  obtain ⟨w,l,i,j,nd,len,ok⟩ := run n
  have lower := scan_width hn w l i j nd len ok
  rw [Fintype.card_fin] at lower
  have upper : r n ≤ (a+1)*(n+1)^k := (h n).trans (Nat.mul_le_mul_right _ (Nat.le_succ a))
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ n+2 by omega)
  omega

theorem strict_scan (K : Type) [Field K] : Scans K ⊂ BranchAnswers K :=
  ⟨scan_subset,fun back => legal_hard K (back (legal_branch K))⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
