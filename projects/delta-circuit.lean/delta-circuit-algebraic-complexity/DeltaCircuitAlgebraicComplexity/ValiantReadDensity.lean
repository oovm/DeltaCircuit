import DeltaCircuitAlgebraicComplexity.ValiantReadWindow

/-! A positive fraction of the declared variables may be chosen by the
formula itself. Require only these variables to have sub-cubic-root
multiplicity. A dense chain defeats this condition at any formula size. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

variable {K : Type} [Field K]

def SparseReads (K : Type) [Field K] : Set (Family K) :=
  {p | Admissible p ∧ ∃ (s t : ℕ → ℕ) (m : ℕ), Bounded s ∧ 0 < m ∧
    (∀ n, ∃ R, Ledger (p.poly n) (s n) R ∧ lowFraction R (t n+1) m) ∧
    ∀ b : ℕ, ∃ N, ∀ n ≥ N, (b*t n)^3 ≤ Fintype.card (p.vars n)}

theorem sparse_subset : SparseReads K ⊆ VF K := by
  rintro p ⟨adm,s,t,m,⟨a,d,cost⟩,_,all,_⟩
  refine ⟨adm,a,d,fun n => ?_⟩
  obtain ⟨R,h,_⟩ := all n
  exact ⟨_,h.tree,cost n⟩

theorem density_gap {m n t : ℕ} (big : 16*m ≤ n)
    (share : n+2 ≤ m*(4*(t+1)+4)) :
    Fintype.card (Vars n) < (16*m*t)^3 := by
  have le : 2*(n+2) ≤ 16*m*t := by nlinarith
  simp only [Vars,Var,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left le 3)
  nlinarith [Nat.zero_le (n^3)]

def resize (K : Type) [Field K] (k : ℕ → ℕ) : Family K where
  vars n := Vars (k n)
  finite _ := inferInstance
  poly n := squareEntry K (k n)

theorem resize_excluded (K : Type) [Field K] {k : ℕ → ℕ}
    (large : ∀ a N, ∃ n ≥ N, a ≤ k n) : resize K k ∉ SparseReads K := by
  rintro ⟨_,s,t,m,_,_,all,rate⟩
  obtain ⟨N,bound⟩ := rate (16*m)
  obtain ⟨n,hn,wide⟩ := large (16*m) N
  obtain ⟨R,h,few⟩ := all n
  change Ledger (squareEntry K (k n)) (s n) R at h
  have share := h.fraction (show 0 < t n+1 by omega) few
  exact (density_gap wide share).not_ge (bound n hn)

theorem chain_excluded (K : Type) [Field K] : family K ∉ SparseReads K :=
  resize_excluded K (k := id) (fun a N => ⟨N+a,by omega,by simp⟩)

theorem strict_branch (K : Type) [Field K] : SparseReads K ⊂ VBP K :=
  ⟨fun _ h => vf_subset_vbp (sparse_subset h),fun back =>
    chain_excluded K (back (family_in_vbp K))⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
