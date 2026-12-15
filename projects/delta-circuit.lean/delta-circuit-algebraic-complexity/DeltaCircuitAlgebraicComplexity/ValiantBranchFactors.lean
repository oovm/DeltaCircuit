import DeltaCircuitAlgebraicComplexity.ValiantBranchProbe

/-! All continuations of the same gate at the same cut share one prefix. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open MvPolynomial Finset
open scoped Classical

variable {V σ K I : Type} [Field K] [Fintype I]
  {a : σ → V} {side : I → Finset V} {L : I → (σ → K) → K}
  {T : Finset V} {f g : (σ → K) → K}

/-- Every prefix has a fixed owner set and a fixed value function.
Only its continuation may change from gate to gate. -/
def Factors (a : σ → V) (side : I → Finset V) (L : I → (σ → K) → K)
    (T : Finset V) (f : (σ → K) → K) : Prop :=
  ∃ R : I → (σ → K) → K,
    (∀ i z, R i z ≠ 0 → side i ⊆ T) ∧
    (∀ i z y, (∀ j, a j ∈ T → a j ∉ side i → z j = y j) → R i z = R i y) ∧
    ∀ z, f z = ∑ i, L i z * R i z

theorem Factors.zero : Factors a side L T 0 :=
  ⟨0,by simp,by simp,by simp⟩

theorem Factors.here (i : I) : Factors a side L (side i) (L i) := by
  refine ⟨fun j _ => if i = j then 1 else 0,?_,by simp,?_⟩
  · intro j z h
    by_cases e : i = j
    · rw [e]
    · simp [e] at h
  · intro z
    simp

theorem Factors.add (x : Factors a side L T f) (y : Factors a side L T g) :
    Factors a side L T (f+g) := by
  obtain ⟨r,sr,hr,er⟩ := x
  obtain ⟨s,ss,hs,es⟩ := y
  refine ⟨fun i z => r i z + s i z,?_,?_,?_⟩
  · intro i z h
    by_contra bad
    exact h (by dsimp only; rw [not_not.mp (mt (sr i z) bad),not_not.mp (mt (ss i z) bad),zero_add])
  · intro i z w h
    dsimp only
    rw [hr i z w h,hs i z w h]
  · intro z
    simp only [Pi.add_apply,er,es,mul_add,sum_add_distrib]

theorem Factors.scale (x : Factors a side L T f) (c : K) :
    Factors a side L T (fun z => f z * c) := by
  obtain ⟨r,sr,hr,er⟩ := x
  refine ⟨fun i z => r i z * c,fun i z h => sr i z (left_ne_zero_of_mul h),?_,?_⟩
  · intro i z w h
    dsimp only
    rw [hr i z w h]
  · intro z
    simp only [er,sum_mul,mul_assoc]

theorem Factors.sub (x : Factors a side L T f) (y : Factors a side L T g) :
    Factors a side L T (f-g) := by
  have e : f-g = f+(fun z => g z * (-1)) := by ext z; simp [sub_eq_add_neg]
  rw [e]
  exact x.add (y.scale _)

/-- An atom can be appended without enlarging the list of prefixes.
A prefix containing its owner has zero continuation before this step. -/
theorem Factors.extend {j : σ} (x : Factors a side L (T.erase (a j)) f)
    (hj : a j ∈ T) : Factors a side L T (fun z => f z * z j) := by
  obtain ⟨r,sr,hr,er⟩ := x
  refine ⟨fun i z => r i z * z j,?_,?_,?_⟩
  · intro i z h
    exact (sr i z (left_ne_zero_of_mul h)).trans (erase_subset ..)
  · intro i z w h
    dsimp only
    rw [hr i z w (fun k hk => h k (mem_of_mem_erase hk))]
    by_cases e : r i w = 0
    · simp [e]
    · rw [h j hj (fun mem => notMem_erase _ _ (sr i w e mem))]
  · intro z
    simp only [er,sum_mul,mul_assoc]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
