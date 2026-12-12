import DeltaCircuitAlgebraicComplexity.ValiantCommonKernel
import DeltaCircuitAlgebraicComplexity.ValiantChainCut

/-! Removing the first slot by one weighted response annihilates a
low-rank head batch and preserves the budgets at all later prefix cuts. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Prefix
open Mixed

abbrev Input (Q : Type) := ℕ → Q × Q

variable {K Q : Type} [Field K] {n k : ℕ} {f : Input Q → K}

def splice (k : ℕ) (x y : Input Q) (i : ℕ) : Q × Q :=
  if i < k then x i else y i

def cut (k : ℕ) (i : ℕ) := decide (k ≤ i)

theorem local_splice (k : ℕ) : Profile.Local (cut k) (splice (Q := Q) k) := by
  intro i
  by_cases e : i < k
  · simp [cut, splice, e, Nat.not_le.mpr e]
  · simp [cut, splice, e, Nat.le_of_not_gt e]

def PreRank (k : ℕ) (f : Input Q → K) (n : ℕ) : Prop :=
  Separated (fun x y => f (splice k x y)) n

def push (z b : Q) (e : Input Q) : Input Q
  | 0 => (z,b)
  | i+1 => e i

theorem splice_push (k : ℕ) (z b : Q) (x y : Input Q) :
    splice (k+1) (push z b x) (push b b y) = push z b (splice k x y) := by
  funext i
  cases i <;> simp [splice, push]

variable [Fintype Q]

def reduce (b : Q) (w : Q → K) (f : Input Q → K) (e : Input Q) : K :=
  ∑ z, f (push z b e) * w z

theorem PreRank.reduce_tail (rank : PreRank (k+1) f n) (b : Q) (w : Q → K) :
    PreRank k (reduce b w f) n := by
  obtain ⟨A, iA, u, v, size, eq⟩ := rank
  refine ⟨A, iA, fun r x => ∑ z, u r (push z b x) * w z,
    fun r y => v r (push b b y), size, ?_⟩
  intro x y
  dsimp only at eq ⊢
  unfold reduce
  simp_rw [← splice_push k _ b x y, eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun r _ =>
    Finset.sum_congr rfl (fun z _ => mul_right_comm _ _ _))

theorem PreRank.kill_head (rank : PreRank 1 f n) (small : n < Fintype.card Q) (b : Q) :
    ∃ (w : Q → K) (j : Q), w j ≠ 0 ∧ ∀ e, reduce b w f e = 0 := by
  have one : Separated (fun z e => f (push z b e)) n := by
    obtain ⟨A, iA, u, v, size, eq⟩ := rank
    refine ⟨A, iA, fun r z => u r (fun _ => (z,b)),
      fun r e => v r (push b b e), size, ?_⟩
    intro z e
    have mix : splice 1 (fun _ => (z,b)) (push b b e) = push z b e := by
      funext i
      cases i <;> simp [splice, push]
    simpa only [mix] using eq (fun _ => (z,b)) (push b b e)
  exact one.annihilate small

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Prefix
