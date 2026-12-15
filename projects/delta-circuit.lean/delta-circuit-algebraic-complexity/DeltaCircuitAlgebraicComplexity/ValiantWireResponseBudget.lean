import DeltaCircuitAlgebraicComplexity.ValiantWireExternalRank

/-! Do not assume the other pivots are silent. Charge their combined
interference only by its actual dimension in the same quotient. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

namespace Motion

def width (K : Type) [Field K] {V : Type} [AddCommGroup V]
    [Module K V] {T : Type} (f : T → V) :=
  Module.finrank K (Submodule.span K (Set.range f))

omit [Fintype I] in
theorem balance_dim {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {S : Finset I} {R : ↥S → V} (li : LinearIndependent K R)
    (A B : ↥S → V) (eq : ∀ i, R i = A i + B i) :
    S.card ≤ width K A + width K B := by
  let U := Submodule.span K (Set.range A)
  let W := Submodule.span K (Set.range B)
  have both : ∀ i, R i ∈ U ⊔ W := by
    intro i
    rw [eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span
      (Set.mem_range_self i))) (Submodule.mem_sup_right (Submodule.subset_span
        (Set.mem_range_self i)))
  have hi := space_bound li _ both
  have dim := Submodule.finrank_sup_add_finrank_inf_eq U W
  exact hi.trans ((Nat.le_add_right _ _).trans_eq dim)

def peers (S : Finset I) (a : I → Ends E Bool) (o : Input E w) (u v : I → Table E K w)
    (i : ↥S) (e : E) (M : Fin w → Fin w → K) :=
  ∑ j ∈ S.erase i.val, drift e M (piece (a j) o (u j) (v j))

omit [Fintype E] in
theorem partition (S : Finset I) (i : ↥S) (e : E) (M : Fin w → Fin w → K) :
    rivals a o u v i e M =
      drift e M (externalSum S a o u v) + peers S a o u v i e M := by
  let F := fun j => piece (a j) o (u j) (v j)
  let T := univ \ S
  have eq : externalSum S a o u v = fun z => ∑ j : ↥T, F j z := by
    funext z
    change (∑ j ∈ T, F j) z = _
    rw [Finset.sum_apply]
    exact (sum_finset_coe (fun j => F j z) T).symm
  have linear (s : Bool) (A : Fin w → Fin w → K) :
      shift s e A (externalSum S a o u v) = ∑ j ∈ T, shift s e A (F j) := by
    rw [eq,← sum_finset_coe]
    funext z
    rw [Finset.sum_apply]
    exact shift_sum s e A (fun j : ↥T => F j) z
  have sub : S.erase i.val ⊆ univ.erase i.val :=
    by intro j hj; exact mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_univ _⟩
  have sets : univ.erase i.val \ S.erase i.val = T := by
    ext j
    by_cases same : j = i.val
    · simp [T,same,i.property]
    · simp [T,same]
  unfold rivals
  rw [← sum_sdiff sub,sets]
  congr 1
  rw [drift,linear,linear,← sum_sub_distrib]
  rfl

end Motion
open Motion

theorem Preferred.rank_budget (h : Preferred penalty m o a u v)
    (S : Finset I) (side : I → Bool)
    (e : ↥S → E) (b d : ↥S → Fin w → K)
    (back : ∀ i : ↥S, e i ∈ backwards (a i))
    (line : ∀ i : ↥S, along (e i) (b i) (piece (a i) o (u i) (v i)))
    (norm : ∀ i, ∑ t, d i t * b i t = 1) :
    let Q := (outside S o a u v side).mkQ
    let M := fun i => dyad (b i) (d i)
    S.card ≤ Motion.width K (fun i => Q (drift (e i) (M i) (externalSum S a o u v))) +
      Motion.width K (fun i => Q (peers S a o u v i (e i) (M i))) := by
  intro Q M
  apply balance_dim (h.joint_rivals S side e b d back line norm)
  intro i
  rw [Motion.partition S i,map_add]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
