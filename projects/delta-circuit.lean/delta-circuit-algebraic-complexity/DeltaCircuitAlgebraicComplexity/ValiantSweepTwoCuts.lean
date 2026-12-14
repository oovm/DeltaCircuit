import DeltaCircuitAlgebraicComplexity.ValiantSweepInterpolate

/-! A cheap full table and a cheap wrong part cannot coexist on
different wide cuts if many diagonal entries survive. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {d m n r s : ℕ}
  {e c : Side} {f : Ports Q d → K}

def twoCost (r s : ℕ) := (1+r)*(1+r)*(r*(r*s*s)+s) + (r+r)

theorem twoCost_mono {u v : ℕ} (hr : r ≤ u) (hs : s ≤ v) : twoCost r s ≤ twoCost u v := by
  unfold twoCost
  gcongr

theorem two_cut_disagreement (a : Q) {g : Ports Q d → K}
    (offEq : ∀ z, Off z → g z = f z) (root : c 0 = true)
    (large : m ≤ (boundary c d).card) (wide : m ≤ (boundary e d).card)
    (full : Separated (fun x y => f (join e x y)) r)
    (low : Separated (fun x y => g (join c x y)) s) :
    (changed f g).card ≤ twoCost r s * Fintype.card Q ^ (d-m) := by
  obtain ⟨U,V,H,k,hu,hv,hk,hH,same⟩ := reconstruct_from a offEq full low
  let D := fun z => exclude K a e true U z * exclude K a e false V z *
    (H z + (-1 : K) * g z)
  have neg : Separated (fun x y => (-1 : K) * g (join c x y)) s := by
    have one := Separated.single (fun _ : Ports Q d => (-1 : K)) (fun _ : Ports Q d => (1 : K))
    simpa only [mul_one,one_mul] using one.mul low
  have cost : Separated (fun x y => D (join c x y)) ((1+U.card)*(1+V.card)*(k+s)) :=
    ((exclude_cost K a c e true U).mul (exclude_cost K a c e false V)).mul (hH.add neg)
  have zero (z) (off : Off z) : D z = 0 := by
    by_cases l : stamp a e true z ∈ U
    · simp [D,exclude,l]
    by_cases h : stamp a e false z ∈ V
    · simp [D,exclude,h]
    simp [D,offEq z off,same z l h]
  let A := univ.filter fun x : PathWord Q d => stamp a e true (line x) ∈ U
  let B := univ.filter fun x : PathWord Q d => stamp a e false (line x) ∈ V
  have cover : changed f g ⊆ live line D ∪ (A ∪ B) := by
    intro x hx
    by_cases l : stamp a e true (line x) ∈ U
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,l⟩))
    by_cases h : stamp a e false (line x) ∈ V
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    have eq : D (line x) = f (line x) - g (line x) := by
      simp [D,exclude,l,h,same _ l h,sub_eq_add_neg]
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by
      rw [eq]; exact sub_ne_zero.mpr (mem_filter.mp hx).2⟩)
  have ab := (card_union_le A B).trans (Nat.add_le_add (stamped_count a true U wide)
    (stamped_count a false V wide))
  apply (card_le_card cover).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (one_diagonal a root large cost zero) ab).trans
  rw [← add_mul,← add_mul]
  unfold twoCost
  gcongr

theorem two_cut_bound (a : Q) (root : c 0 = true)
    (large : m ≤ (boundary c d).card) (wide : m ≤ (boundary e d).card)
    (full : Separated (fun x y => f (join e x y)) r)
    (low : Separated (fun x y => wrongPart f (join c x y)) s) :
    (live line f).card ≤ twoCost r s * Fintype.card Q ^ (d-m) := by
  have eq : changed f (wrongPart f) = live line f := by
    ext x
    have diag : ¬ Off (line x) := fun ho => ho rfl
    have val : wrongPart f (line x) = 0 := by simp [wrongPart,diag]
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,by
      rw [← val]; exact (mem_filter.mp h).2⟩,fun h => mem_filter.mpr ⟨mem_univ _,by
      rw [val]; exact (mem_filter.mp h).2⟩⟩
  rw [← eq]
  exact two_cut_disagreement a (fun z off => by simp [wrongPart,off]) root large wide full low

theorem across_forces_wrong (a : Q) (root : c 0 = true)
    (large : m ≤ (boundary c d).card) (wide : m ≤ (boundary e d).card)
    (many : Thick f m (twoCost r s)) (low : ¬ Expensive f e r) :
    Expensive (wrongPart f) c s := by
  unfold Expensive at low
  push Not at low
  obtain ⟨u,hu,le⟩ := low
  intro v hv
  apply lt_of_not_ge
  intro small
  exact many.not_ge ((two_cut_bound a root large wide hu hv).trans
    (Nat.mul_le_mul_right _ (twoCost_mono le small)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
