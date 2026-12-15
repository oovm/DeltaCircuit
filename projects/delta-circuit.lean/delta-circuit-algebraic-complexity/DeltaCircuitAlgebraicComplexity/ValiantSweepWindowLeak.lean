import DeltaCircuitAlgebraicComplexity.ValiantSweepWindow

/-! Charge only real nonzero entries whose faults are confined to S
and which miss fewer than k of its edges. All outside states are kept. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W K : Type} [Field K] [Fintype W] {d k b : ℕ} {S : Finset (Fin d)}
  {F : Ports W d → K} {c : Side}

def InWindow (S : Finset (Fin d)) (k : ℕ) (z : Ports W d) : Prop :=
  Off z ∧ breaksAt z ⊆ S ∧ S.card < (breaksAt z).card + k

def windowHits (F : Ports W d → K) (S : Finset (Fin d)) (k : ℕ) :=
  univ.filter fun z => InWindow S k z ∧ F z ≠ 0

theorem window_far (sub : S ⊆ across d c) (size : k ≤ S.card) {x y : PathWord W d}
    (hit : window S c F x y ≠ 0) (out : y ∉ windowNear S k x) :
    outsideWord S x = outsideWord S y ∧
    join c (line x) (line y) ∈ windowHits F S k := by
  have eq : outsideWord S x = outsideWord S y := by
    by_contra ne
    exact hit (ite_eq_right ne)
  have few : (S.filter fun i => x i = y i).card < k := by
    by_contra! le
    obtain ⟨T,small,sz⟩ := exists_subset_card_eq le
    apply out
    refine mem_biUnion.mpr ⟨T,mem_powersetCard.mpr
      ⟨small.trans (filter_subset _ _),sz⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro i hi
    rcases mem_union.mp hi with outside | inside
    · exact congrFun eq ⟨i,mem_compl.mp outside⟩
    · exact (mem_filter.mp (small inside)).2
  have large : S.card < (breaksAt (join c (line x) (line y))).card + k := by
    rw [window_breaks sub eq]
    have h := card_filter_add_card_filter_not (s := S) (fun i => x i = y i)
    rw [← h,add_comm]
    exact Nat.add_lt_add_left few _
  refine ⟨eq,mem_filter.mpr ⟨mem_univ _,⟨?_,?_,large⟩,?_⟩⟩
  · intro same
    have none : (breaksAt (join c (line x) (line y))).card = 0 := by
      simp [breaksAt,same]
    omega
  · rw [window_breaks sub eq]
    exact filter_subset _ _
  · rwa [window,ite_eq_left eq] at hit

private theorem outside_spec {X : Type} [Fintype X] {A : X → X → K}
    {U : X → Finset X} {x y : X} (h : y ∈ outside A U x) : A x y ≠ 0 ∧ y ∉ U x := by
  obtain ⟨yes,no⟩ := mem_sdiff.mp h
  exact ⟨(mem_filter.mp yes).2,no⟩

theorem window_mass (sub : S ⊆ across d c) (size : k ≤ S.card) (F : Ports W d → K) :
    Live.mass (window S c F) (windowNear S k) ≤ (windowHits F S k).card := by
  let M := window S c F
  let D := (Live.diagonal M).sigma (outside M (windowNear S k))
  have recover {z : Σ _ : PathWord W d, PathWord W d} (hz : z ∈ D) :
      outsideWord S z.1 = outsideWord S z.2 ∧
        join c (line z.1) (line z.2) ∈ windowHits F S k := by
    obtain ⟨yes,no⟩ := outside_spec (mem_sigma.mp hz).2
    exact window_far sub size yes no
  rw [Live.mass,← card_sigma]
  apply card_le_card_of_injOn (fun z => join c (line z.1) (line z.2))
  · intro z hz
    exact (recover hz).2
  · rintro ⟨x,y⟩ h ⟨u,v⟩ h' he
    have pair : x = u ∧ y = v := window_inj sub (recover h).1 (recover h').1 he
    obtain ⟨rfl,rfl⟩ := pair
    rfl

def WindowLow (S : Finset (Fin d)) (c : Side) (b : ℕ) (F : Ports W d → K) : Prop :=
  ∃ r ≤ Fintype.card W^(d-S.card) * b, Separated (window S c F) r

theorem window_leak_of_rank (sub : S ⊆ across d c) (size : k ≤ S.card)
    (low : WindowLow S c b F) (t : ℕ) :
    (live line F).card * (t+1) ≤
      Fintype.card W^(d-S.card) * b * (S.card.choose k * Fintype.card W^(S.card-k)+t) * (t+1)
      + (windowHits F S k).card := by
  obtain ⟨r,le,rep⟩ := low
  have h := Live.sparse rep (windowNear S k) (window_near_card S k) t
  have diag : Live.diagonal (window S c F) = live line F := by
    have same (x : PathWord W d) : join c (line x) (line x) = line x := by
      ext i <;> simp [join]
    simp only [Live.diagonal,window,ite_true,same,live]
  rw [diag] at h
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le))
    (window_mass sub size F))

theorem window_leak (sub : S ⊆ across d c) (size : k ≤ S.card)
    (low : Readable c b F) (t : ℕ) :
    (live line F).card * (t+1) ≤
      Fintype.card W^(d-S.card) * b * (S.card.choose k * Fintype.card W^(S.card-k)+t) * (t+1)
      + (windowHits F S k).card :=
  window_leak_of_rank sub size (window_cost S low) t

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
