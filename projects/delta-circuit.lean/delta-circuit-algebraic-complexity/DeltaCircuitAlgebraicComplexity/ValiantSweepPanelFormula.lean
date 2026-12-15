import DeltaCircuitAlgebraicComplexity.ValiantSweepPanelClasses

/-! Choose a source type, then one of its wide cuts. Neither subtotal
forced by that cut can belong to the source type. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live ChoiceTree
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {d p h t L b₀ : ℕ} {a b : Q}
  {f : Atom d t → Ports Q d → K} {c : Side}

theorem excludes_fit (pure : Pure f) (few : Fintype.card (Atom d t) ≤ Fintype.card Q ^ p)
    (wide : 13 ≤ Fintype.card Q) (big : p ≤ b₀) {j : ↥(blockTypes d t)}
    (hard : Unfillable (blockSum f j) c (Fintype.card Q ^ b₀)) : ¬ j.val c := by
  intro ok
  obtain ⟨r,le,cost⟩ := block_read pure j ok
  exact ((unfillable_both hard).1 r cost).not_ge
    (le.trans (few.trans (Nat.pow_le_pow_right (by omega) big)))

theorem three_types (pure : Pure f) (few : Fintype.card (Atom d t) ≤ Fintype.card Q ^ p)
    (wide : 13 ≤ Fintype.card Q) (pos : 1 ≤ L)
    (pair : GroupPair f c p h L) (i : ↥(blockTypes d t)) (ok : i.val c) :
    ∃ j : ↥(blockTypes d t), j.val ≠ i.val ∧ ¬ j.val c ∧
      Unfillable (blockSum f j) c (Fintype.card Q ^ groupExponent p (p+h) L) ∧
      ∀ T : ChoiceTree, T.leaves ≤ L → accepts j.val T →
        ∃ k : ↥(blockTypes d t), k.val ≠ i.val ∧ k.val ≠ j.val ∧ ¬ k.val c ∧
          ∀ v, directions c T v → Unfillable (blockSum f k) v (Fintype.card Q^(p+h)) ∧
            ∀ u, k.val u → h < transfer d v u := by
  obtain ⟨j,hard,all⟩ := pair
  have big : p ≤ groupExponent p (p+h) L := by
    have le := Nat.mul_le_mul_left (p+(p+h)) pos
    unfold groupExponent
    rw [mul_one] at le
    omega
  have miss := excludes_fit pure few wide big hard
  refine ⟨j,fun eq => miss (eq.symm ▸ ok),miss,hard,fun T size can => ?_⟩
  obtain ⟨k,ne,hk⟩ := all T size can
  have other := excludes_fit pure few wide (Nat.le_add_right p h) (hk c (base c T)).1
  exact ⟨k,fun eq => other (eq.symm ▸ ok),ne,other,hk⟩

def GroupTable (K : Type) [Field K] (d p h L t : ℕ) (a b : Q) : Prop :=
  let m := panelWidth p h L
  (∃ u, WideAt d m t u) ∧
  ∃ f : Atom d t → Ports Q d → K, Pure f ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, f i z) ∧
    ∀ c, c 0 = true → m ≤ (boundary c d).card → GroupPair f c p h L

theorem formula_group_table [DecidableEq Q]
    (small : Formula (entry K (List.range (d+1)) a b) (2^t))
    (wide : 13 ≤ Fintype.card Q) (few : allowance d t ≤ Fintype.card Q ^ p)
    (long : 2^panelWidth p h L < 2*(d+1)) (hd : panelWidth p h L ≤ d) :
    GroupTable K d p h L t a b := by
  obtain ⟨f,pure,eq⟩ := atom_expansion (products_of_formula List.nodup_range (by simp) small)
  obtain ⟨u,hu,root⟩ := oriented t long
  refine ⟨⟨fun i => u i.1,fun i => ⟨(hu i.1).1,root _,?_⟩⟩,f,pure,eq,
    fun _ => distinct_groups pure eq wide ((atom_count d t).trans few) long hd⟩
  rw [← across_card]
  exact (hu i.1).2

theorem collapse_group_table (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ L h d W : ℕ, let p := 8*k+1; let m := panelWidth p h L
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W+12 < w ∧ allowance d t < w^p ∧
          ∀ a b : Fin w, GroupTable K d p h L t a b := by
  obtain ⟨_,A,k,form⟩ := Chain.collapse small (Path.family_in_vbp K)
  refine ⟨k,fun L h d W hd long => ?_⟩
  obtain ⟨w,t,wide,fit,few⟩ := Live.scale A k d (8*k+1) (W+12)
  rw [Nat.choose_self,mul_one] at few
  refine ⟨w,t,wide,few,fun a b => ?_⟩
  obtain ⟨_,tr,cost⟩ := Path.project_formula (branch K (List.range (d+1)) a b) (form _)
  have bound : Formula (entry K (List.range (d+1)) a b) (2^t) := ⟨_,tr,cost.trans fit⟩
  apply formula_group_table bound _ _ long hd
  · rw [Fintype.card_fin]; omega
  · rw [Fintype.card_fin]; exact few.le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
