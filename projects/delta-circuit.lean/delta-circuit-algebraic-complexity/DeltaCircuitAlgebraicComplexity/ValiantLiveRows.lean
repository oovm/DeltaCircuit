import DeltaCircuitAlgebraicComplexity.ValiantBlockCut

/-! Select actual rows of a separated table. They must jointly meet
each column whose diagonal entry survives. Dense exceptions can be
counted separately before the row selection. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
open Finset
open scoped Classical

variable {X K : Type} [Fintype X] [Field K] {r : ℕ} {F : X → X → K}

def diagonal (F : X → X → K) := univ.filter (fun x => F x x ≠ 0)

def visible (F : X → X → K) (S : Finset X) (x : X) :=
  S.filter (fun y => F x y ≠ 0)

/-- At most r actual rows cover every live diagonal position in S.
All selected rows themselves belong to S. -/
theorem select (h : Separated F r) (S : Finset X) (live : S ⊆ diagonal F) :
    ∃ B ⊆ S, B.card ≤ r ∧ S ⊆ B.biUnion (visible F S) := by
  obtain ⟨A,iA,u,v,size,eq⟩ := h
  let U : ↥S → A → K := fun x i => u i x
  obtain ⟨I,p,inj,span,li⟩ := exists_linearIndependent' K U
  let _ := Fintype.ofInjective p inj
  let B := univ.image (fun i => (p i).val)
  have cost : B.card ≤ r := by
    refine card_image_le.trans ?_
    rw [card_univ]
    simpa only [Module.finrank_pi,size] using li.fintype_card_le_finrank
  refine ⟨B,?_,cost,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (p i).property
  intro y hy
  by_contra miss
  have zero (i : I) : F (p i) y = 0 := by
    by_contra bad
    exact miss (mem_biUnion.mpr ⟨(p i).val,mem_image.mpr ⟨i,mem_univ i,rfl⟩,
      mem_filter.mpr ⟨hy,bad⟩⟩)
  let read : (A → K) →ₗ[K] K :=
    ∑ i, (v i y) • (LinearMap.proj i : (A → K) →ₗ[K] K)
  have answer (x : ↥S) : read (U x) = F x y := by
    rw [eq]
    simp [read,U,LinearMap.sum_apply,mul_comm]
  have kill : Submodule.span K (Set.range U) ≤ LinearMap.ker read := by
    rw [← span,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr ((answer (p i)).trans (zero i))
  have m := kill (Submodule.subset_span (Set.mem_range_self (f := U) ⟨y,hy⟩))
  exact (mem_filter.mp (live hy)).2 ((answer ⟨y,hy⟩).symm.trans (LinearMap.mem_ker.mp m))

theorem small_rows (h : Separated F r) (S : Finset X) (live : S ⊆ diagonal F)
    {n : ℕ} (bound : ∀ x ∈ S, (visible F S x).card ≤ n) :
    S.card ≤ r * n := by
  obtain ⟨B,sub,cost,all⟩ := select h S live
  exact (card_le_card all).trans
    ((card_biUnion_le_card_mul B _ n (fun x hx => bound x (sub hx))).trans
      (Nat.mul_le_mul_right _ cost))

def outside (F : X → X → K) (near : X → Finset X) (x : X) :=
  visible F (diagonal F) x \ near x

def mass (F : X → X → K) (near : X → Finset X) :=
  ∑ x ∈ diagonal F, (outside F near x).card

/-- Restrict both indices to the same live set. Each exceptional pair
is counted once, even if many coefficients contributed to that entry. -/
theorem sparse (h : Separated F r) (near : X → Finset X) {n : ℕ}
    (bound : ∀ x, (near x).card ≤ n) (t : ℕ) :
    (diagonal F).card * (t+1) ≤ r * (n+t) * (t+1) + mass F near := by
  let D := diagonal F
  let S := D.filter (fun x => (outside F near x).card ≤ t)
  have sub : S ⊆ D := filter_subset _ _
  have cheap : S.card ≤ r * (n+t) := by
    apply small_rows h S sub
    intro x hx
    have inside : visible F S x ⊆ near x ∪ outside F near x := by
      intro y hy
      by_cases close : y ∈ near x
      · exact mem_union_left _ close
      obtain ⟨m,ne⟩ := mem_filter.mp hy
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub m,ne⟩,close⟩)
    exact (card_le_card inside).trans ((card_union_le _ _).trans
      (Nat.add_le_add (bound x) (mem_filter.mp hx).2))
  have dense : (D \ S).card * (t+1) ≤ mass F near := by
    calc
      _ = ∑ _x ∈ D \ S, (t+1) := by simp
      _ ≤ ∑ x ∈ D \ S, (outside F near x).card := by
        apply sum_le_sum
        intro x hx
        obtain ⟨m,ne⟩ := mem_sdiff.mp hx
        exact Nat.lt_of_not_ge fun le => ne (mem_filter.mpr ⟨m,le⟩)
      _ ≤ _ := sum_le_sum_of_subset (sdiff_subset)
  change D.card * _ ≤ _
  rw [← card_sdiff_add_card_eq_card sub,Nat.add_mul,Nat.add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ cheap) dense

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
