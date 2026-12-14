import DeltaCircuitAlgebraicComplexity.ValiantMixedBlocks
import Mathlib.Combinatorics.Pigeonhole

/-! One aggregate direction cannot have large variation on every
interval partition. Work over integers even when the field is finite. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.EdgeProbe
open Finset
open scoped Classical

variable {R : Type} [Fintype R] {d m h : ℕ}

theorem score (d : ℕ) (g : R → Cut) (c : Cut) :
    (width d g : ℤ) - expense d g c = ∑ i ∈ range d, total g i * step c i := by
  unfold width expense total
  rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  simp_rw [Finset.sum_mul]
  rw [sum_comm (s := range d)]
  apply sum_congr rfl
  intro k _
  have e := loss_dot d (g k) c
  unfold dot at e
  omega

theorem amplitude (g : R → Cut) (i : ℕ) (hi : i < d) (small : (active d g i).card ≤ h) :
    -(h : ℤ) ≤ total g i ∧ total g i ≤ h := by
  have count : ((active d g i).card : ℤ) =
      ∑ k : R, if i ∈ boundary (g k) d then (1 : ℤ) else 0 := by
    rw [sum_boole]; rfl
  have le : ∑ k : R, (if i ∈ boundary (g k) d then (1 : ℤ) else 0) ≤ h := by
    rw [← count]
    exact_mod_cast small
  unfold total
  constructor
  · apply le_trans (neg_le_neg le)
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro k _
    cases a : g k i <;> cases b : g k (i+1) <;> simp [step,boundary,hi,a,b]
  · apply le_trans _ le
    apply sum_le_sum
    intro k _
    cases a : g k i <;> cases b : g k (i+1) <;> simp [step,boundary,hi,a,b]

/-- Pick m edge positions whose scaled values lie in an interval of length h. -/
theorem cluster (v : ℕ → ℤ) (pos : 0 < m) (long : 2*m*m ≤ d)
    (bounded : ∀ i < d, -(h : ℤ) ≤ v i ∧ v i ≤ h) :
    ∃ S ⊆ range d, S.card = m ∧ ∃ t : ℤ, -(m : ℤ)*h ≤ t ∧ t ≤ (m : ℤ)*h ∧
      ∀ i ∈ S, t ≤ (m : ℤ)*v i ∧ (m : ℤ)*v i ≤ t + h := by
  let val := fun i => (m : ℤ) * (v i + h)
  let box := fun i => (val i / (h+1 : ℤ)).toNat
  have hp : 0 < (h : ℤ)+1 := by omega
  have mp : 0 < (m : ℤ) := by omega
  have nn (i : ℕ) (hi : i < d) : 0 ≤ val i / (h+1 : ℤ) :=
    Int.ediv_nonneg (mul_nonneg mp.le (by have := bounded i hi; omega)) hp.le
  have maps (i : ℕ) (hi : i ∈ range d) : box i ∈ range (2*m) := by
    have ub := mul_le_mul_of_nonneg_left (bounded i (mem_range.mp hi)).2 mp.le
    have lt : val i / (h+1 : ℤ) < 2*(m : ℤ) := by
      apply (Int.ediv_lt_iff_lt_mul hp).mpr
      unfold val
      rw [mul_add,show 2*(m : ℤ)*(h+1) = (m : ℤ)*h + m*h + 2*m by ring]
      omega
    simp only [mem_range,box]
    omega
  obtain ⟨r,_,many⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps
    (nonempty_range_iff.mpr (by omega)) (n := m) (by simpa using long)
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq many
  let t := (r : ℤ) * (h+1) - (m : ℤ)*h
  have bounds (i : ℕ) (hi : i ∈ S) : t ≤ (m : ℤ)*v i ∧ (m : ℤ)*v i ≤ t + h := by
    obtain ⟨mem,same⟩ := mem_filter.mp (sub hi)
    have eq : val i / (h+1 : ℤ) = r := (Int.toNat_of_nonneg (nn i (mem_range.mp mem))).symm.trans
      (congrArg Nat.cast same)
    have lo := Int.ediv_mul_le (val i) hp.ne'
    have up := Int.lt_ediv_add_one_mul_self (val i) hp
    rw [eq] at lo up
    rw [add_mul,one_mul] at up
    unfold val at lo up
    rw [mul_add (m : ℤ) (v i)] at lo up
    unfold t
    omega
  have inside : S ⊆ range d := sub.trans (filter_subset _ _)
  obtain ⟨i,hi⟩ := card_pos.mp (card.symm ▸ pos : 0 < S.card)
  have up := (bounds i hi).1.trans
    (mul_le_mul_of_nonneg_left (bounded i (mem_range.mp (inside hi))).2 mp.le)
  refine ⟨S,inside,card,t,?_,up,bounds⟩
  have nnr := mul_nonneg (Int.natCast_nonneg r) hp.le
  unfold t
  rw [neg_mul]
  omega

/-- With changes confined to a cluster, the constant part telescopes.
The other part is charged only at the selected edges. -/
theorem limited (v : ℕ → ℤ) (pos : 0 < m) {S : Finset ℕ}
    (sub : S ⊆ range d) (card : S.card = m) {t : ℤ}
    (lo : -(m : ℤ)*h ≤ t) (up : t ≤ (m : ℤ)*h)
    (close : ∀ i ∈ S, t ≤ (m : ℤ)*v i ∧ (m : ℤ)*v i ≤ t + h)
    (c : Cut) (ok : boundary c d ⊆ S) :
    ∑ i ∈ range d, v i * step c i ≤ 2*(h : ℤ) := by
  let err := fun i => ((m : ℤ)*v i - t) * step c i
  have small : ∑ i ∈ range d, err i ≤ (m : ℤ)*h := by
    have outside (i : ℕ) (hi : i ∈ range d) (missing : i ∉ S) : err i = 0 := by
      have same : c i = c (i+1) := by
        by_contra ne
        exact missing (ok (mem_filter.mpr ⟨hi,ne⟩))
      simp [err,step,same]
    rw [← sum_subset sub outside]
    calc
      _ ≤ ∑ _i ∈ S, (h : ℤ) := by
        apply sum_le_sum
        intro i hi
        have e := close i hi
        cases h₀ : c i <;> cases h₁ : c (i+1) <;>
          simp [err,step,h₀,h₁] <;> omega
      _ = _ := by simp [card]
  have fixed : t * (∑ i ∈ range d, step c i) ≤ (m : ℤ)*h := by
    unfold step
    rw [sum_range_sub' (fun i => if c i then (1 : ℤ) else 0)]
    rw [neg_mul] at lo
    cases c 0 <;> cases c d <;> simp <;> omega
  apply Int.le_of_mul_le_mul_left _ (show (0 : ℤ) < m by omega)
  calc
    _ = (∑ i ∈ range d, err i) + t * (∑ i ∈ range d, step c i) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold err
      ring
    _ ≤ (m : ℤ)*h + m*h := add_le_add small fixed
    _ = _ := by ring

theorem weak_edges (g : R → Cut) (pos : 0 < m) (long : 2*m*m ≤ d)
    (small : ∀ i, (active d g i).card ≤ h) :
    ∃ S ⊆ range d, S.card = m ∧
      ∀ c : Cut, boundary c d ⊆ S → width d g ≤ expense d g c + 2*h := by
  obtain ⟨S,sub,card,t,lo,up,close⟩ := cluster (total g) pos long
    (fun i hi => amplitude g i hi (small i))
  refine ⟨S,sub,card,fun c ok => ?_⟩
  have bound := limited (total g) pos sub card lo up close c ok
  rw [← score] at bound
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.EdgeProbe
