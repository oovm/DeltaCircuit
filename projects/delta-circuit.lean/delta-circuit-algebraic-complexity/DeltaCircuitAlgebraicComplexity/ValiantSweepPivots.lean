import DeltaCircuitAlgebraicComplexity.ValiantSweepCoreFormula

/-! Choose free coefficients for the relations on wrong addresses.
Each extra free coordinate pays for at most n additional erased rows.
After maximization the same coordinates determine every relation even
if an adversary erases a fresh set of at most n rows. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset
open scoped Classical

variable {J X K : Type} [Field K] [Fintype J]
  {g : J → X → K} {bad : X → Prop} {n : ℕ} {E : Finset X} {F : Finset J}

def combine (g : J → X → K) (v : J → K) (x : X) := ∑ i, v i * g i x

def Silent (g : J → X → K) (bad : X → Prop) (E : Finset X) (v : J → K) : Prop :=
  ∀ x, bad x → x ∉ E → combine g v x = 0

def FreeOn (g : J → X → K) (bad : X → Prop) (E : Finset X) (F : Finset J) : Prop :=
  ∀ p : J → K, ∃ v, Silent g bad E v ∧ ∀ i ∈ F, v i = p i

def Detects (g : J → X → K) (bad : X → Prop) (E : Finset X) (F : Finset J) (n : ℕ) : Prop :=
  ∀ D : Finset X, D.card ≤ n → ∀ v, Silent g bad (E ∪ D) v → (∀ i ∈ F, v i = 0) →
    ∀ i, v i = 0

omit [Fintype J] in
theorem zeros_outside {v : J → K} (vanish : ∀ i ∈ F, v i = 0) {j : J} (nz : v j ≠ 0) :
    j ∉ F := fun hj => nz (vanish j hj)

theorem combine_step (g : J → X → K) (v u : J → K) (a : K) (x : X) :
    combine g (fun i => v i + a * u i) x = combine g v x + a * combine g u x := by
  simp only [combine,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem extend_free (free : FreeOn g bad E F) {D : Finset X} {u : J → K}
    (quiet : Silent g bad (E ∪ D) u) (zero : ∀ i ∈ F, u i = 0) {j : J} (nz : u j ≠ 0) :
    FreeOn g bad (E ∪ D) (insert j F) := by
  intro p
  obtain ⟨v,ok,agree⟩ := free p
  let a := (p j - v j) / u j
  refine ⟨fun i => v i + a * u i,?_,?_⟩
  · intro x h out
    rw [combine_step,ok x h (fun hx => out (mem_union_left _ hx)),quiet x h out]
    simp
  · intro i hi
    rcases mem_insert.mp hi with rfl | h
    · simp only [a,div_mul_cancel₀ _ nz]
      abel
    · simp [zero i h,agree i h]

theorem robust_pivots (g : J → X → K) (bad : X → Prop) (n : ℕ) :
    ∃ (E : Finset X) (F : Finset J), E.card ≤ F.card * n ∧ (∀ x ∈ E, bad x) ∧
      FreeOn g bad E F ∧ Detects g bad E F n := by
  let ok := fun F : Finset J => ∃ E : Finset X, E.card ≤ F.card * n ∧
    (∀ x ∈ E, bad x) ∧ FreeOn g bad E F
  let L := univ.filter ok
  have ne : L.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,∅,by simp,by simp,?_⟩⟩
    exact fun _ => ⟨fun _ => 0,by simp [Silent,combine],by simp⟩
  obtain ⟨F,hF,maximal⟩ := L.exists_max_image card ne
  obtain ⟨E,size,wrong,free⟩ := (mem_filter.mp hF).2
  refine ⟨E,F,size,wrong,free,?_⟩
  intro D small u quiet zero j
  by_contra nz
  let A := D.filter bad
  have bounded : A.card ≤ n := (card_filter_le _ _).trans small
  have kept : Silent g bad (E ∪ A) u := by
    intro x h out
    apply quiet x h
    intro hx
    exact out ((mem_union.mp hx).elim (mem_union_left _)
      (fun hd => mem_union_right _ (mem_filter.mpr ⟨hd,h⟩)))
  have larger : ok (insert j F) := by
    refine ⟨E ∪ A,?_,?_,extend_free free kept zero nz⟩
    · rw [card_insert_of_notMem (zeros_outside zero nz),Nat.succ_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add size bounded)
    · intro x hx
      exact (mem_union.mp hx).elim (wrong x) (fun ha => (mem_filter.mp ha).2)
  have le := maximal _ (mem_filter.mpr ⟨mem_univ _,larger⟩)
  rw [card_insert_of_notMem (zeros_outside zero nz)] at le
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
