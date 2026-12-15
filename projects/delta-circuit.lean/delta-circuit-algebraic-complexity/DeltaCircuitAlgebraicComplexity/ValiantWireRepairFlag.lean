import DeltaCircuitAlgebraicComplexity.ValiantWireCommonSink

/-! A single descending filtration for every rank-one repair of one
cut group. The family of directions need not be finite. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Matrix Submodule Module
open scoped Classical

variable {K X : Type} [Field K] [Fintype X] [DecidableEq X]

/-- Left directions actually reached from W by a dyad in D. -/
def reached (D : Submodule K (Matrix X X K)) (W : Submodule K (X → K)) : Set (X → K) :=
  {x | ∃ y, vecMulVec x y ∈ D ∧ ∃ z ∈ W, y ⬝ᵥ z ≠ 0}

def descend (D : Submodule K (Matrix X X K)) (W : Submodule K (X → K)) :=
  span K (reached D W)

omit [DecidableEq X] in
theorem descend_mono (D : Submodule K (Matrix X X K)) : Monotone (descend D) := by
  intro V W le
  apply span_mono
  rintro x ⟨y,mem,z,hz,nz⟩
  exact ⟨y,mem,z,le hz,nz⟩

/-- No nonzero subspace can be covered by the images of its own vectors.
Even if the images leave W, their span cannot contain W. -/
theorem no_self_cover (D : Submodule K (Matrix X X K))
    (unit : ∀ M ∈ D, IsUnit (1 - M)) {W : Submodule K (X → K)}
    (cover : W ≤ descend D W) : W = ⊥ := by
  let T := ↥(reached D W)
  let x : T → X → K := fun i => i.val
  have spec (i : T) : ∃ y, vecMulVec (x i) y ∈ D ∧ ∃ z ∈ W, y ⬝ᵥ z ≠ 0 := i.property
  choose y hy using spec
  by_cases live : ∃ i, x i ≠ 0
  · obtain ⟨i,_,sink⟩ := common_sink D unit x y (fun j => (hy j).1) live
    obtain ⟨z,hz,nz⟩ := (hy i).2
    exfalso
    apply nz
    have hz' : z ∈ span K (reached D W) := cover hz
    clear hz nz
    induction hz' using Submodule.span_induction with
    | mem a ha => exact sink ⟨a,ha⟩
    | zero => exact dotProduct_zero _
    | add a b _ _ ha hb => rw [dotProduct_add,ha,hb,add_zero]
    | smul c a _ ha => rw [dotProduct_smul,ha,smul_zero]
  · apply eq_bot_iff.mpr
    refine cover.trans (span_le.mpr ?_)
    intro a ha
    have z : a = 0 := by
      by_contra h
      exact live ⟨⟨a,ha⟩,h⟩
    rw [z]
    exact zero_mem _

def repairFlag (D : Submodule K (Matrix X X K)) : ℕ → Submodule K (X → K)
  | 0 => ⊤
  | n+1 => descend D (repairFlag D n)

omit [DecidableEq X] in
theorem flag_step (D : Submodule K (Matrix X X K)) (n : ℕ) :
    repairFlag D (n+1) ≤ repairFlag D n := by
  induction n with
  | zero => exact le_top
  | succ n ih => exact descend_mono D ih

theorem flag_dim (D : Submodule K (Matrix X X K))
    (unit : ∀ M ∈ D, IsUnit (1 - M)) (n : ℕ) :
    finrank K (repairFlag D n) ≤ Fintype.card X - n := by
  induction n with
  | zero => rw [repairFlag,finrank_top,finrank_pi,Nat.sub_zero]
  | succ n ih =>
    have le := flag_step D n
    rcases le.eq_or_lt with eq | lt
    · have zero := no_self_cover D unit (W := repairFlag D n) eq.ge
      rw [eq,zero]
      simp
    · have less := Submodule.finrank_lt_finrank_of_lt lt
      omega

theorem flag_end (D : Submodule K (Matrix X X K))
    (unit : ∀ M ∈ D, IsUnit (1 - M)) :
    repairFlag D (Fintype.card X) = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  exact Nat.eq_zero_of_le_zero (by simpa using flag_dim D unit (Fintype.card X))

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
