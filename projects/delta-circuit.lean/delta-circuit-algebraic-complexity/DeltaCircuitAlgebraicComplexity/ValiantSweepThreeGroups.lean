import DeltaCircuitAlgebraicComplexity.ValiantSweepSliceGroup

/-! Reconstruct both outside groups in the middle direction. The
same two pairs of boundary masks protect all prescribed entries. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {d m r s t u : ℕ}
  {c e : Side} {f g h : Ports Q d → K}

def cleanCost (r : ℕ) := (1+r)*(1+r)

theorem clean_group (a : Q) (wide : m ≤ (boundary e d).card)
    (full : Separated (cutTable e f) r)
    (off : ∀ z, Off z → g z = f z) (low : SliceBound c e g s) :
    ∃ M H : Ports Q d → K, ∃ p k : ℕ,
      p ≤ cleanCost r ∧ k ≤ r * (r*s*s) ∧
      Separated (cutTable c M) p ∧ Separated (cutTable c H) k ∧
      (∀ z, M z ≠ 0 → H z = f z) ∧
      (univ.filter fun x : PathWord Q d => M (line x) = 0).card ≤
        (r+r) * Fintype.card Q ^ (d-m) := by
  obtain ⟨U,V,H,k,hu,hv,hk,cost,eq⟩ := slice_reconstruct a off full low
  let M := fun z => exclude K a e true U z * exclude K a e false V z
  refine ⟨M,H,_,k,Nat.mul_le_mul (Nat.add_le_add_left hu 1) (Nat.add_le_add_left hv 1),
    hk,(exclude_cost K a c e true U).mul (exclude_cost K a c e false V),cost,?_,?_⟩
  · intro z nz
    apply eq
    · intro hit
      simp [M,exclude,hit] at nz
    · intro hit
      simp [M,exclude,hit] at nz
  let A := univ.filter fun x : PathWord Q d => stamp a e true (line x) ∈ U
  let B := univ.filter fun x : PathWord Q d => stamp a e false (line x) ∈ V
  have cover : (univ.filter fun x : PathWord Q d => M (line x) = 0) ⊆ A ∪ B := by
    intro x hx
    have zero := (mem_filter.mp hx).2
    by_cases l : stamp a e true (line x) ∈ U
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,l⟩)
    by_cases v : stamp a e false (line x) ∈ V
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,v⟩)
    simp [M,exclude,l,v] at zero
  apply (card_le_card cover).trans
  apply (card_union_le A B).trans
  rw [add_mul]
  exact Nat.add_le_add ((stamped_count a true U wide).trans (Nat.mul_le_mul_right _ hu))
    ((stamped_count a false V wide).trans (Nat.mul_le_mul_right _ hv))

def threeCost (r s t : ℕ) :=
  cleanCost r * cleanCost t * (r*(r*(s+t)*(s+t)) + s + t*(t*(s+r)*(s+r))) +
    ((r+r)+(t+t))

theorem three_groups (a : Q) (root : c 0 = true)
    (wide : m ≤ (boundary c d).card) (left : m ≤ (boundary e d).card)
    (right : m ≤ (boundary (turnCut c e) d).card)
    (cf : Separated (cutTable e f) r) (cg : Separated (cutTable c g) s)
    (ch : Separated (cutTable (turnCut c e) h) t)
    (quiet : ∀ z, Off z → f z + g z + h z = 0) :
    (live line (f + g + h)).card ≤ threeCost r s t * Fintype.card Q ^ (d-m) := by
  have offF (z) (bad : Off z) : (-(g+h)) z = f z := by
    have sum := quiet z bad
    rw [add_assoc] at sum
    exact (eq_neg_of_add_eq_zero_left sum).symm
  have offH (z) (bad : Off z) : (-(g+f)) z = h z := by
    have sum := quiet z bad
    rw [add_comm (f z)] at sum
    exact neg_eq_of_add_eq_zero_right sum
  have back : turnCut c (turnCut c e) = e := by
    funext i
    cases hc : c i <;> cases he : e i <;> simp [turnCut,hc,he]
  have cf' : Separated (cutTable (turnCut c (turnCut c e)) f) r := by rwa [back]
  obtain ⟨M,F,p,k,hp,hk,cm,cF,eqF,exF⟩ := clean_group a left cf offF (slice_pair cg ch)
  obtain ⟨N,H,q,l,hq,hl,cn,cH,eqH,exH⟩ := clean_group a right ch offH (slice_pair cg cf')
  let D := M * N * (F + g + H)
  have cost : Separated (cutTable c D) (p*q*(k+s+l)) :=
    (cm.mul cn).mul ((cF.add cg).add cH)
  have same (z) (hm : M z ≠ 0) (hn : N z ≠ 0) :
      D z = M z * N z * (f z + g z + h z) := by
    simp only [D,Pi.mul_apply,Pi.add_apply,eqF z hm,eqH z hn]
  have zero (z) (bad : Off z) : D z = 0 := by
    by_cases hm : M z = 0
    · simp [D,hm]
    by_cases hn : N z = 0
    · simp [D,hn]
    rw [same z hm hn,quiet z bad,mul_zero]
  let A := univ.filter fun x : PathWord Q d => M (line x) = 0
  let B := univ.filter fun x : PathWord Q d => N (line x) = 0
  have cover : live line (f + g + h) ⊆ live line D ∪ (A ∪ B) := by
    intro x hx
    by_cases hm : M (line x) = 0
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hm⟩))
    by_cases hn : N (line x) = 0
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hn⟩))
    apply mem_union_left
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [same _ hm hn]
    exact mul_ne_zero (mul_ne_zero hm hn) (mem_filter.mp hx).2
  apply (card_le_card cover).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (one_diagonal a root wide cost zero)
    ((card_union_le A B).trans (Nat.add_le_add exF exH))).trans
  rw [← add_mul,← add_mul]
  unfold threeCost
  gcongr

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
