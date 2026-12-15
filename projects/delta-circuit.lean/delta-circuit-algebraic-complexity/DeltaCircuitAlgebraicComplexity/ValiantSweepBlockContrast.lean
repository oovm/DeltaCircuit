import DeltaCircuitAlgebraicComplexity.ValiantSweepCentre

/-! A single product of block consistency checks can pass the
incompatibility test against many centres. This example does not
assert that the products sum to the required path indicator. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W K : Type} [Field K] {d b p r q : ℕ} {A S D : Finset (Fin d)} {c e : Side}

def blockGate (K : Type) [Field K] (A : Finset (Fin d)) (z : Ports W d) : K :=
  if breaksAt z ⊆ A then 1 else 0

theorem blockGate_read (K : Type) [Field K] (sub : across d c ⊆ A) :
    Readable c 1 (blockGate (W := W) K A) := by
  let check := fun (t : Bool) (z : Ports W d) =>
    ∀ i : Fin d, i ∉ A → c i.val = t → z.1 i = z.2 i
  let side := fun (t : Bool) (z : Ports W d) => if check t z then (1 : K) else 0
  refine ⟨1,le_rfl,?_⟩
  have eq : cutTable c (blockGate K A) = fun x y : Ports W d => side false x * side true y := by
    funext x y
    have flat (i : Fin d) (hi : i ∉ A) : c (i.val+1) = c i.val := by
      by_contra h
      exact hi (sub (mem_filter.mpr ⟨mem_univ _,Ne.symm h⟩))
    have test : breaksAt (join c x y) ⊆ A ↔ check false x ∧ check true y := by
      constructor
      · intro ok
        constructor
        · intro i hi h
          by_contra ne
          exact hi (ok (mem_filter.mpr ⟨mem_univ _,by simpa [join,flat i hi,h] using ne⟩))
        · intro i hi h
          by_contra ne
          exact hi (ok (mem_filter.mpr ⟨mem_univ _,by simpa [join,flat i hi,h] using ne⟩))
      · rintro ⟨l,h⟩ i bad
        by_contra hi
        apply (mem_filter.mp bad).2
        cases hc : c i.val
        · simpa [join,flat i hi,hc] using l i hi hc
        · simpa [join,flat i hi,hc] using h i hi hc
    by_cases l : check false x <;> by_cases h : check true y <;>
      simp [cutTable,blockGate,test,side,l,h]
  rw [eq]
  exact Separated.single _ _

variable [Fintype W]

theorem blockGate_fits (K : Type) [Field K] (hb : 1 ≤ b) (inside : A ⊆ D) (gap : (S ∩ D).card+2*p < S.card)
    (c e : Side) (r : ℕ) :
    FitsWindow (W := W) A c b p r (blockGate K D) (fun _ => 1) ∧
    FitsWindow (W := W) S e b p r (blockGate K D) (fun _ => 0) := by
  have one : Readable c b (fun _ : Ports W d => (1 : K)) := by
    refine ⟨1,hb,?_⟩
    change Separated (fun _ _ : Ports W d => (1 : K)) 1
    simpa only [mul_one] using
      Separated.single (fun _ : Ports W d => (1 : K)) (fun _ : Ports W d => (1 : K))
  have zero : Readable e b (fun _ : Ports W d => (0 : K)) := ⟨0,Nat.zero_le _,Separated.zero⟩
  refine ⟨⟨window_cost A one,?_⟩,⟨window_cost S zero,?_⟩⟩
  · intro T sub _
    have empty : missesOn (W := W) (blockGate K D) (fun _ => 1) T = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨_,eq,ne⟩ := (mem_filter.mp hz).2
      exact ne (ite_eq_left (eq.symm ▸ sub.trans inside : breaksAt z ⊆ D))
    simp [empty]
  · intro T inc sz
    have empty : missesOn (W := W) (blockGate K D) (fun _ => 0) T = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨_,eq,ne⟩ := (mem_filter.mp hz).2
      apply ne
      apply ite_eq_right
      intro sub
      rw [eq] at sub
      have := card_le_card (subset_inter inc sub)
      omega
    simp [empty]

theorem blockGate_conflict (K : Type) [Field K] (cross : A ⊆ across d c)
    (sub : S ⊆ across d e) (size : 4*p+2+r ≤ A.card)
    (sizeS : 4*p+2+r ≤ S.card) (inside : A ⊆ D) (gap : (S ∩ D).card+2*p < S.card) (hb : 1 ≤ b) (cap : b+b ≤ Fintype.card W^p)
    (wide : 32+8*2^d ≤ Fintype.card W) (hq : 1 ≤ q) :
    Incompatible (W := W) A S c e b p r q (blockGate K D) := by
  intro v u own centre
  have fit := blockGate_fits (W := W) K hb inside gap c e r
  have lv : 2*2*(live line ((fun _ => (1 : K)) - v)).card ≤ Fintype.card W^d := by
    apply sparse_diagonal cross size _ (by omega) wide
    · have same : windowHits ((fun _ => (1 : K)) - v) A (2*p+1) =
          windowHits (blockGate K D - v) A (2*p+1) := by
        ext z
        simp only [windowHits,mem_filter,mem_univ,true_and,Pi.sub_apply]
        exact and_congr_right fun hz => by rw [blockGate,ite_eq_left (hz.2.1.trans inside)]
      rw [same]
      exact own.2.hits.trans (Nat.le_mul_of_pos_left _ (by decide))
    · obtain ⟨t,le,h⟩ := fit.1.1.sub own.1
      exact ⟨t,le.trans (Nat.mul_le_mul_left _ cap),h⟩
  have lu : 2*2*(live line ((fun _ => (0 : K)) - u)).card ≤ Fintype.card W^d := by
    apply sparse_diagonal (p := p) (r := r) sub sizeS _ (by omega) wide
    · have same : windowHits ((fun _ => (0 : K)) - u) S (2*p+1) =
          windowHits (blockGate K D - u) S (2*p+1) := by
        ext z
        simp only [windowHits,mem_filter,mem_univ,true_and,Pi.sub_apply]
        apply and_congr_right
        intro hz
        have out : ¬ breaksAt z ⊆ D := by
          intro h
          have := card_le_card (subset_inter hz.2.1 h)
          have := hz.2.2
          omega
        rw [blockGate,ite_eq_right out]
      rw [same]
      exact centre.2.hits.trans (Nat.le_mul_of_pos_left _ (by decide))
    · obtain ⟨t,le,h⟩ := fit.2.1.sub centre.1
      exact ⟨t,le.trans (Nat.mul_le_mul_left _ cap),h⟩
  have cover : (univ : Finset (PathWord W d)) ⊆
      live line ((fun _ => (1 : K)) - v) ∪ live line ((fun _ => (0 : K)) - u) ∪ live line (v-u) := by
    intro x _
    simp only [mem_union,live,mem_filter,mem_univ,true_and,Pi.sub_apply,sub_ne_zero]
    by_contra! h
    exact one_ne_zero ((h.1.1.trans h.2).trans h.1.2.symm)
  have count := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_univ,Fintype.card_fun,Fintype.card_fin] at count
  have pos := pow_pos (by omega : 0 < Fintype.card W) d
  exact lt_of_lt_of_le (by omega : Fintype.card W^d < 4*(live line (v-u)).card)
    (Nat.mul_le_mul_right _ (by omega))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
