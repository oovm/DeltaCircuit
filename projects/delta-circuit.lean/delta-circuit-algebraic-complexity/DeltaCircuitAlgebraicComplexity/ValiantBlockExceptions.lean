import DeltaCircuitAlgebraicComplexity.ValiantBlockRepairCost

/-! A missing block and a block of arbitrarily large degree each count
as one exception. Only the number of such blocks per monomial matters. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.BlockRead
open MvPolynomial Finset SparseOperators
open scoped Classical

variable {I A K : Type} [DecidableEq I] [DecidableEq A] [Fintype A] [Field K]

def loadAt (d : I × A →₀ ℕ) (i : I) := ∑ a : A, d (i,a)

theorem fix_once {d : I × A →₀ ℕ} {i : I} (h : loadAt d i = 1) (c : K) :
    fixBlock i (monomial d c) = monomial d c := by
  have pos : ∃ a, d (i,a) ≠ 0 := by
    by_contra! hz
    simp [loadAt,hz] at h
  obtain ⟨a,ha⟩ := pos
  have le : Finsupp.single (i,a) 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero ha)
  obtain ⟨r,rfl⟩ := exists_add_of_le le
  have z : ∀ b : A, r (i,b) = 0 := by
    simp [loadAt,Finsupp.single_apply,sum_add_distrib] at h
    exact h
  have away : i ∉ r.support.image Prod.fst := by
    intro mem
    obtain ⟨⟨j,b⟩,hb,eq⟩ := mem_image.mp mem
    change j = i at eq
    subst j
    exact Finsupp.mem_support_iff.mp hb (z b)
  rw [monomial_single_add,pow_one,fix_apply,sum_eq_single_of_mem a (mem_univ _)]
  · rw [map_mul,pin_away r c i away,bind₁_X_right]
    simp [pin]
  · intro b _ ne
    simp [pin,ne]

variable [Fintype I]

def exceptions (d : I × A →₀ ℕ) := univ.filter fun i => loadAt d i ≠ 1

def Almost (k : ℕ) (p : Poly I A K) : Prop := ∀ d ∈ p.support, (exceptions d).card ≤ k

theorem trim_almost {p : Poly I A K} {k : ℕ} (few : Almost k p)
    (l : List I) (nd : l.Nodup) : trim fixBlock l k p = full fixBlock l p := by
  conv_lhs => rw [as_sum p]
  conv_rhs => rw [as_sum p]
  apply exact_sum fixBlock commute
  intro d hd
  unfold bad
  rw [← List.toFinset_card_of_nodup (nd.filter _)]
  apply le_trans _ (few d hd)
  apply card_le_card
  intro i hi
  have ne := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
  simp only [decide_eq_true_eq] at ne
  exact mem_filter.mpr ⟨mem_univ _,fun eq => ne (fix_once eq _)⟩

theorem almost_restore [Nonempty A] {p q : Poly I A K} {k s : ℕ}
    (h : Formula p s) (few : Almost k p)
    (qc : q.totalDegree ≤ Fintype.card I) (qz : ∀ i, erase i q = 0)
    (same : ∀ z, eval (unit z) p = eval (unit z) q) :
    Formula q ((s+2)*((Fintype.card A+1)*(Fintype.card I+1))^k) := by
  obtain ⟨d,tr,c⟩ := trim_tree h (univ : Finset I).toList k
  have eq : full fixBlock (univ : Finset I).toList p = q := by
    refine (full_congr _ (nodup_toList _) p q ?_).trans (normalized qc qz _)
    intro z
    have e : freeze (univ : Finset I).toList z =
        (fun j => C (unit z j) : I × A → Poly I A K) := by
      funext x
      simp [freeze]
    rw [e,bind_scalar,bind_scalar,same]
  rw [trim_almost few _ (nodup_toList _),eq] at tr
  rw [length_toList,card_univ] at c
  exact ⟨d,tr,by omega⟩

theorem exact_almost {q : Poly I A K} (qc : q.totalDegree ≤ Fintype.card I)
    (qz : ∀ i, erase i q = 0) (k : ℕ) : Almost k q := by
  intro d hd
  obtain ⟨z,rfl⟩ := support_record qc qz hd
  have e : exceptions (index z) = ∅ := by
    ext i
    simp [exceptions,loadAt,exponent]
  simp [e]

end DeltaCircuit.AlgebraicComplexity.Valiant.BlockRead
