import DeltaCircuitAlgebraicComplexity.ValiantBlockRead

/-! Exact one-hot formulation of the first strict inclusion over every
field. Erasing a slot is a formal polynomial test, not a point test. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain
open BlockRead MvPolynomial Finset
open scoped Classical

variable {I Q K : Type} [Field K] [Fintype Q] [DecidableEq Q]

theorem erase_entry [DecidableEq I] (K : Type) [Field K] (l : List I) (a b : Q)
    (i : I) (hi : i ∈ l) : BlockRead.erase i (entry K l a b) = 0 := by
  induction l generalizing b with
  | nil => simp at hi
  | cons j l ih =>
    rw [BlockRead.erase,entry,map_sum]
    apply sum_eq_zero
    intro t _
    rw [map_mul,bind₁_X_right]
    rcases List.mem_cons.mp hi with rfl|mem
    · simp [WeightFilter.scale]
    · have e := ih t mem
      unfold BlockRead.erase at e
      rw [e,zero_mul]

theorem unit_entry (K : Type) [Field K] (l : List I) (a b : Q) (z : I → Q × Q) :
    eval (BlockRead.unit z) (entry K l a b) = if wires z l a b then 1 else 0 := by
  induction l generalizing b with
  | nil => by_cases h : a = b <;> simp [entry,wires,h]
  | cons i l ih =>
    rw [entry,map_sum,sum_eq_single_of_mem (z i).1 (mem_univ _)]
    · rw [map_mul,ih,eval_X,wires]
      by_cases h : (z i).2 = b <;> simp [BlockRead.unit,Prod.ext_iff,h]
    · intro j _ ne
      simp [BlockRead.unit,Prod.ext_iff,Ne.symm ne]

variable {n : ℕ}

def Passes (p : MvPolynomial (Vars n) K) : Prop :=
  p.totalDegree ≤ n+2 ∧
  (∀ i, BlockRead.erase i p = 0) ∧
  ∀ z, eval (BlockRead.unit z) p = if wires z (slots n) 0 0 then 1 else 0

theorem passes_square (K : Type) [Field K] (n : ℕ) : Passes (squareEntry K n) := by
  refine ⟨(squareEntry_homogeneous K n).totalDegree_le,fun i => ?_,
    unit_entry K (slots n) 0 0⟩
  apply erase_entry
  cases i <;> simp [slots,List.mem_ofFn]
  exact em _

theorem passes_iff (p : MvPolynomial (Vars n) K) : Passes p ↔ p = squareEntry K n := by
  constructor
  · rintro ⟨cap,zero,ok⟩
    obtain ⟨cap',zero',ok'⟩ := passes_square K n
    exact BlockRead.recover (by simpa using cap) zero (by simpa using cap') zero'
      (fun z => (ok z).trans (ok' z).symm)
  · rintro rfl
    exact passes_square K n

theorem strict_iff_block_tests (K : Type) [Field K] :
    VF K ⊂ VBP K ↔ ∀ a d : ℕ, ∃ n, ∀ p : MvPolynomial (Vars n) K,
      Formula p (a*(n+1)^d) → ¬ Passes p := by
  rw [separation_iff]
  constructor
  · intro hard a d
    by_contra! small
    apply hard
    refine ⟨(family_in_vbp K).1,a,d,fun n => ?_⟩
    obtain ⟨p,hp,ok⟩ := small n
    rw [(passes_iff p).mp ok] at hp
    exact hp
  · rintro fail ⟨_,a,d,h⟩
    obtain ⟨n,bad⟩ := fail a d
    exact bad _ (h n) (passes_square K n)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain
