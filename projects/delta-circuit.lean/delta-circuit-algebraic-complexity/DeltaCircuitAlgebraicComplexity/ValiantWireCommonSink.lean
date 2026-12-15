import DeltaCircuitAlgebraicComplexity.ValiantWireChainLimit

/-! Simultaneous restriction for an arbitrarily large family of
absorbable dyads. A finite basis of left vectors suffices, even if
the original field and the family are infinite. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset Matrix Submodule Module
open scoped Classical

variable {K X T E I : Type} [Field K] [Fintype X] [DecidableEq X]
  [Fintype E] [Fintype I] {m w n : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

/-- If the family contains a nonzero left vector, one original right
vector annihilates *every* left vector of the family. -/
theorem common_sink (D : Submodule K (Matrix X X K))
    (unit : ∀ M ∈ D, IsUnit (1 - M)) (x y : T → X → K)
    (mem : ∀ i, vecMulVec (x i) (y i) ∈ D) (live : ∃ i, x i ≠ 0) :
    ∃ i, x i ≠ 0 ∧ ∀ j, y i ⬝ᵥ x j = 0 := by
  obtain ⟨B,p,_,same,li⟩ := exists_linearIndependent' K x
  have : Finite B := li.finite
  let _ := Fintype.ofFinite B
  have rep (j : T) : ∃ d : B → K, ∑ k, d k • x (p k) = x j := by
    apply (mem_span_range_iff_exists_fun K (v := x ∘ p)).mp
    rw [same]
    exact subset_span (Set.mem_range_self _)
  have pos : (univ : Finset B).Nonempty := by
    by_contra empty
    obtain ⟨j,nz⟩ := live
    obtain ⟨d,eq⟩ := rep j
    rw [not_nonempty_iff_eq_empty.mp empty,sum_empty] at eq
    exact nz eq.symm
  obtain ⟨i,_,sink⟩ := rank_one_sink D unit univ pos (x ∘ p) (y ∘ p) (fun k _ => mem (p k))
  refine ⟨p i,li.ne_zero i,fun j => ?_⟩
  obtain ⟨d,eq⟩ := rep j
  rw [← eq,dotProduct_sum]
  exact sum_eq_zero fun k hk => by
    have h : y (p i) ⬝ᵥ x (p k) = 0 := sink k hk
    rw [dotProduct_smul,h,smul_zero]

omit [DecidableEq X] in
theorem annihilator_proper (x : T → X → K) (y : X → K) (nz : y ≠ 0)
    (zero : ∀ i, y ⬝ᵥ x i = 0) : finrank K (span K (Set.range x)) < Fintype.card X := by
  have less : span K (Set.range x) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro full
    let f : (X → K) →ₗ[K] K :=
      { toFun := fun z => y ⬝ᵥ z
        map_add' := fun a b => dotProduct_add y a b
        map_smul' := fun c a => dotProduct_smul c y a }
    have le : span K (Set.range x) ≤ LinearMap.ker f := by
      rw [span_le]
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (zero i)
    rw [full] at le
    apply nz
    funext i
    have hit := LinearMap.mem_ker.mp (le (show Pi.single i (1 : K) ∈
      (⊤ : Submodule K (X → K)) from mem_top))
    change y ⬝ᵥ (Pi.single i 1 : X → K) = 0 at hit
    simpa [dotProduct,Pi.single_apply] using hit
  simpa only [finrank_top,finrank_pi] using Submodule.finrank_lt_finrank_of_lt less

theorem Least.left_defect (h : Least m o a u v) (S : Finset I) (c : Ends E Bool)
    (wide : m ≤ crossings c) (same : ∀ i ∈ S, a i = c) (side : I → Bool)
    (x y : T → ↥S → K)
    (mem : ∀ i, block S c o u v (vecMulVec (x i) (y i)) ∈ outside S o a u v side)
    (live : ∃ i, x i ≠ 0) (nz : ∀ i, x i ≠ 0 → y i ≠ 0) :
    finrank K (span K (Set.range x)) < S.card := by
  obtain ⟨i,hi,zero⟩ := common_sink _ (h.repair_unit S c wide same side) x y mem live
  simpa only [Fintype.card_coe] using annihilator_proper x (y i) (nz i hi) zero

theorem Least.strict_chain (h : Least m o a u v) (S : Finset I) (c : Ends E Bool)
    (wide : m ≤ crossings c) (same : ∀ i ∈ S, a i = c) (side : I → Bool)
    (x y : Fin n → ↥S → K)
    (mem : ∀ i, block S c o u v (vecMulVec (x i) (y i)) ∈ outside S o a u v side)
    (pos : 0 < n) (start : ∀ i : Fin n, i.val = 0 → x i ≠ 0)
    (last : ∀ i : Fin n, i.val+1 = n → y i ≠ 0)
    (link : ∀ i j : Fin n, i.val + 1 = j.val → y i ⬝ᵥ x j ≠ 0) :
    n < S.card := by
  have li := chain_independent _ (h.repair_unit S c wide same side) x y mem start link
  have nz (i : Fin n) (_ : x i ≠ 0) : y i ≠ 0 := by
    by_cases endpt : i.val+1 = n
    · exact last i endpt
    intro eq
    exact link i ⟨i.val+1,by omega⟩ rfl (by rw [eq,zero_dotProduct])
  have dim := h.left_defect S c wide same side x y mem ⟨⟨0,pos⟩,start _ rfl⟩ nz
  rwa [finrank_span_eq_card li,Fintype.card_fin] at dim

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
