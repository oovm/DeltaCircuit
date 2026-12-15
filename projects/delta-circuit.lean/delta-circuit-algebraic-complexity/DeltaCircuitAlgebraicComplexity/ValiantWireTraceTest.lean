import DeltaCircuitAlgebraicComplexity.ValiantWireTrace

/-! One functional reads the entire coefficient trace and annihilates
the whole specified outside space. No division by the group size. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

theorem extend_mod {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (B : V →ₗ[K] W)
    (D : Submodule K W) (q : V →ₗ[K] K) (kill : ∀ x, B x ∈ D → q x = 0) :
    ∃ φ : W →ₗ[K] K, D ≤ LinearMap.ker φ ∧ ∀ x, φ (B x) = q x := by
  let f := D.mkQ.comp B
  obtain ⟨s,inv⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩))
  obtain ⟨ψ,ext⟩ := LinearMap.exists_extend (q.comp s)
  refine ⟨ψ.comp D.mkQ,?_,fun x => ?_⟩
  · intro z hz
    change ψ (D.mkQ z) = 0
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero D).mpr hz,map_zero]
  · have same : f (s (f.rangeRestrict x)) = f x :=
      congrArg Subtype.val (LinearMap.congr_fun inv (f.rangeRestrict x))
    have mem : B (s (f.rangeRestrict x) - x) ∈ D := by
      apply (Submodule.Quotient.mk_eq_zero D).mp
      change f _ = 0
      rw [map_sub,same,sub_self]
    have z := kill _ mem
    rw [map_sub,sub_eq_zero] at z
    exact (LinearMap.congr_fun ext (f.rangeRestrict x)).trans z

theorem Least.trace_test [IsAlgClosed K] (h : Least m o a u v)
    (S : Finset I) (c : Ends E Bool) (wide : m ≤ crossings c)
    (same : ∀ i ∈ S, a i = c) (side : I → Bool) :
    ∃ φ : Table E K w →ₗ[K] K, outside S o a u v side ≤ LinearMap.ker φ ∧
      ∀ M, φ (block S c o u v M) = M.trace := by
  let tr : Matrix (↥S) (↥S) K →ₗ[K] K :=
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun x M => by simp }
  exact extend_mod (block S c o u v) (outside S o a u v side) tr
    (fun _ mem => h.absorbed_trace S c wide same side mem)

omit [Fintype E] [Fintype I] in
theorem block_single (S : Finset I) (c : Ends E Bool) (o : Input E w)
    (u v : I → Table E K w) (i j : ↥S) :
    block S c o u v (Matrix.single i j 1) = piece c o (u i) (v j) := by
  change (∑ l : ↥S, ∑ k : ↥S, (Matrix.single i j (1 : K)) l k •
    piece c o (u l) (v k)) = _
  simp [Matrix.single_apply,ite_smul,ite_and]

theorem Least.identity_test [IsAlgClosed K] (h : Least m o a u v)
    (S : Finset I) (c : Ends E Bool) (wide : m ≤ crossings c)
    (same : ∀ i ∈ S, a i = c) (side : I → Bool) :
    ∃ φ : Table E K w →ₗ[K] K, outside S o a u v side ≤ LinearMap.ker φ ∧
      (∀ i j : ↥S, φ (piece c o (u i) (v j)) = if i = j then 1 else 0) ∧
      φ (agree K) = (S.card : K) := by
  obtain ⟨φ,kill,read⟩ := h.trace_test S c wide same side
  refine ⟨φ,kill,fun i j => ?_,?_⟩
  · rw [← block_single S c o u v i j,read]
    simp [Matrix.trace,Matrix.single_apply,ite_and]
    by_cases e : i = j
    · subst j; simp
    · simp [e,Ne.symm e]
  · have z := LinearMap.mem_ker.mp (kill (h.gap_mem S c same side))
    rw [map_sub,sub_eq_zero,read,Matrix.trace_one,Fintype.card_coe] at z
    exact z

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
