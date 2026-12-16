import DeltaCircuitAlgebraicComplexity.ValiantWireFacingCube

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}


variable {F : Table E K w} {J : Finset E} {z : Input E w} {r : ℕ}

/-- Only the cut changes: the offending box z and its first mask J
are fixed before any cut is requested. -/
theorem First.minor (h : First F z J)
    (short : ∀ y, (mismatch y).card < (mismatch z).card → F y = 0)
    (c : Ends E Bool) (L : Finset E) (sub : L ⊆ J) (split : ∀ e ∈ L, c.1 e ≠ c.2 e) :
    2^L.card ≤ cutRank c F := by
  let s (u : ↥L → Bool) (e : E) := if he : e ∈ L then u ⟨e,he⟩ else false
  choose x box nz pattern using fun u => h.cube (s u)
  have off (u v : ↥L → Bool) (ne : u ≠ v) : F (splice c (x u) (x v)) = 0 := by
    obtain ⟨e,diff⟩ := Function.ne_iff.mp ne
    have mem := sub e.property
    have neq := (mem_filter.mp (h.inside mem)).2
    apply short
    apply (box u).splice_lt (box v) c e.val (split _ e.property)
    rw [pattern u e mem,pattern v e mem]
    cases hu : u e <;> cases hv : v e <;>
      simp [orient,s,e.property,hu,hv,neq,Ne.symm neq] at diff ⊢
  let A := Matrix.of fun x y => F (splice c x y)
  have diag : A.submatrix x x = Matrix.diagonal (fun u => F (x u)) := by
    ext u v
    by_cases eq : u = v
    · subst v
      simp [A,splice_same]
    · simp [A,Matrix.diagonal_apply,eq,off u v eq]
  have le := A.rank_submatrix_le x x
  rw [diag,Matrix.rank_diagonal] at le
  let all : {u // F (x u) ≠ 0} ≃ (↥L → Bool) :=
    ⟨Subtype.val,fun u => ⟨u,nz u⟩,fun _ => rfl,fun _ => rfl⟩
  rwa [Fintype.card_congr all,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at le

theorem common_mask (pass : Passes r F) (wrong : F ≠ agree K) :
    ∃ J : Finset E, r < J.card ∧ ∀ c : Ends E Bool,
      2 ^ (J.filter fun e => c.1 e ≠ c.2 e).card ≤ cutRank c (F - agree K) := by
  let G := F - agree K
  let pool := univ.filter fun z => G z ≠ 0
  obtain ⟨x,hx⟩ := Function.ne_iff.mp wrong
  have mem : x ∈ pool := mem_filter.mpr ⟨mem_univ _,sub_ne_zero.mpr hx⟩
  obtain ⟨z,hz,minimal⟩ := exists_min_image pool (fun y => (mismatch y).card) ⟨x,mem⟩
  obtain ⟨J,h⟩ := first_exists (F := G) (z := z) (mem_filter.mp hz).2
  have short (y) (less : (mismatch y).card < (mismatch z).card) : G y = 0 := by
    by_contra hit
    exact (not_lt_of_ge (minimal y (mem_filter.mpr ⟨mem_univ _,hit⟩))) less
  exact ⟨J,h.large pass,fun c =>
    h.minor short c _ (filter_subset _ _) (fun _ he => (mem_filter.mp he).2)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
