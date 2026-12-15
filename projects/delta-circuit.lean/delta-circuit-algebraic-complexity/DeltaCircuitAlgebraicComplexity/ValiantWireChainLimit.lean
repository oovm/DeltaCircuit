import DeltaCircuitAlgebraicComplexity.ValiantWireCycle

/-! A chain of nonzero contractions of absorbed rank-one directions
must have independent left vectors if its first one is nonzero. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset Matrix
open scoped Classical

variable {K X T E I : Type} [Field K] [Fintype X] [DecidableEq X]
  [Fintype E] [Fintype I] {m w n : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

def repairs (S : Finset I) (c : Ends E Bool) (o : Input E w)
    (a : I → Ends E Bool) (u v : I → Table E K w) (side : I → Bool) :=
  (outside S o a u v side).comap (block S c o u v)

theorem Least.repair_unit (h : Least m o a u v) (S : Finset I) (c : Ends E Bool)
    (wide : m ≤ crossings c) (same : ∀ i ∈ S, a i = c) (side : I → Bool) :
    ∀ M ∈ repairs S c o a u v side, IsUnit (1 - M) := by
  intro M mem
  simpa only [one_smul] using h.pencil S c wide same side (M := M) mem 1

theorem Least.sink (h : Least m o a u v) (S : Finset I) (c : Ends E Bool)
    (wide : m ≤ crossings c) (same : ∀ i ∈ S, a i = c) (side : I → Bool)
    (R : Finset T) (ne : R.Nonempty) (x y : T → ↥S → K)
    (mem : ∀ l ∈ R, block S c o u v (vecMulVec (x l) (y l)) ∈ outside S o a u v side) :
    ∃ i ∈ R, ∀ j ∈ R, y i ⬝ᵥ x j = 0 :=
  rank_one_sink _ (h.repair_unit S c wide same side) R ne x y mem

/-- On each initial segment the only possible sink is its last index. -/
theorem chain_zero (D : Submodule K (Matrix X X K))
    (unit : ∀ M ∈ D, IsUnit (1 - M)) (x y : Fin n → X → K)
    (mem : ∀ i, vecMulVec (x i) (y i) ∈ D)
    (link : ∀ i j : Fin n, i.val + 1 = j.val → y i ⬝ᵥ x j ≠ 0) :
    ∀ i j, j ≤ i → y i ⬝ᵥ x j = 0 := by
  intro i j le
  obtain ⟨l,hl,zero⟩ := rank_one_sink D unit (Iic i)
    ⟨i,mem_Iic.mpr le_rfl⟩ x y (fun k _ => mem k)
  have last : l = i := by
    by_contra ne
    have less : l < i := lt_of_le_of_ne (mem_Iic.mp hl) ne
    have lt : l.val < i.val := less
    let k : Fin n := ⟨l.val+1,lt_of_le_of_lt lt i.isLt⟩
    exact link l k rfl (zero k (mem_Iic.mpr lt))
  exact last ▸ zero j (mem_Iic.mpr le)

theorem chain_independent (D : Submodule K (Matrix X X K))
    (unit : ∀ M ∈ D, IsUnit (1 - M)) (x y : Fin n → X → K)
    (mem : ∀ i, vecMulVec (x i) (y i) ∈ D)
    (start : ∀ i : Fin n, i.val = 0 → x i ≠ 0)
    (link : ∀ i j : Fin n, i.val + 1 = j.val → y i ⬝ᵥ x j ≠ 0) :
    LinearIndependent K x := by
  apply Fintype.linearIndependent_iff.mpr
  intro d relation i
  by_contra nz
  let U := univ.filter (fun j => d j ≠ 0)
  obtain ⟨j,hj,top⟩ := exists_max_image U Fin.val ⟨i,mem_filter.mpr ⟨mem_univ _,nz⟩⟩
  have nonzero := (mem_filter.mp hj).2
  have earlier (k : Fin n) (ne : k ≠ j) (hk : d k ≠ 0) : k.val < j.val :=
    lt_of_le_of_ne (top k (mem_filter.mpr ⟨mem_univ _,hk⟩)) (fun e => ne (Fin.ext e))
  by_cases first : j.val = 0
  · rw [sum_eq_single_of_mem j (mem_univ _)] at relation
    · exact (smul_ne_zero nonzero (start j first)) relation
    · intro k _ ne
      have z : d k = 0 := by
        by_contra h
        have := earlier k ne h
        omega
      rw [z,zero_smul]
  · let l : Fin n := ⟨j.val-1,by omega⟩
    have prev : l.val+1 = j.val := by simp [l]; omega
    have pair := congrArg (fun z => y l ⬝ᵥ z) relation
    rw [dotProduct_sum,dotProduct_zero,sum_eq_single_of_mem j (mem_univ _)] at pair
    · rw [dotProduct_smul,smul_eq_mul] at pair
      exact (mul_ne_zero nonzero (link l j prev)) pair
    · intro k _ ne
      by_cases h : d k = 0
      · simp [h]
      have le : k ≤ l := by
        have := earlier k ne h
        change k.val ≤ l.val
        omega
      rw [dotProduct_smul,chain_zero D unit x y mem link l k le,smul_zero]

theorem Least.chain_bound (h : Least m o a u v) (S : Finset I) (c : Ends E Bool)
    (wide : m ≤ crossings c) (same : ∀ i ∈ S, a i = c) (side : I → Bool)
    (x y : Fin n → ↥S → K)
    (mem : ∀ i, block S c o u v (vecMulVec (x i) (y i)) ∈ outside S o a u v side)
    (start : ∀ i : Fin n, i.val = 0 → x i ≠ 0)
    (link : ∀ i j : Fin n, i.val + 1 = j.val → y i ⬝ᵥ x j ≠ 0) :
    n ≤ S.card := by
  have li := chain_independent _ (h.repair_unit S c wide same side) x y mem start link
  simpa only [Fintype.card_fin,Module.finrank_pi,Fintype.card_coe] using li.fintype_card_le_finrank

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
