import DeltaCircuitAlgebraicComplexity.ValiantSweepChoiceLabels

/-! Quantify over a tree only after fixing the expansion, source and
first atom. The last atom works for every orientation of its leaves. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live ChoiceTree
open scoped Classical

variable {J K Q : Type} [Field K] {d m h t p L w G : ℕ} {c : Side} {T : ChoiceTree}

def leafExponent (b L : ℕ) := L-1 + b*L

theorem leaf_scale (wide : 9 ≤ w) (few : G ≤ w^p) (h : ℕ) (size : T.leaves ≤ L) :
    budget ((G-1)*w^h) T ≤ w ^ leafExponent (p+h) L := by
  have pos : 0 < w := by omega
  have first := Nat.mul_le_mul_right (w^h) ((Nat.sub_le G 1).trans few)
  rw [← pow_add] at first
  rw [budget_eq,leafExponent,pow_add]
  apply Nat.mul_le_mul
  · exact (Nat.pow_le_pow_left wide _).trans (Nat.pow_le_pow_right pos (Nat.sub_le_sub_right size 1))
  · exact (Nat.pow_le_pow_left first T.leaves).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right pos (Nat.mul_le_mul_left _ size))

theorem leaf_partner [Fintype J] {j : J} {n : ℕ} {f : J → Ports Q d → K} (a : Q)
    (quiet : ∀ z, Off z → ∑ k, f k z = 0)
    (one : accepts (fun e => Separated (cutTable e (f j)) 1) T)
    (hard : Unfillable (f j) c (budget ((Fintype.card J - 1)*n) T)) :
    ∃ k, k ≠ j ∧ ∀ v, directions c T v → Unfillable (f k) v n := by
  let S := univ.erase j
  have eq (z) (hz : Off z) : subtotal f S z = (-f j) z := by
    have sum := sum_erase_add univ (fun k => f k z) (mem_univ j)
    rw [quiet z hz] at sum
    exact eq_neg_of_add_eq_zero_left sum
  have neg : accepts (fun e => Separated (cutTable e (-f j)) 1) T := by
    apply accepts_mono one
    intro e he
    have mul := he.mul
      (Separated.single (fun _ : Ports Q d => (-1 : K)) (fun _ : Ports Q d => (1 : K)))
    simp only [mul_one,mul_neg_one] at mul
    exact mul
  have resistant : Unfillable (-f j) c (budget (S.card*n) T) := by
    have cnt : S.card = Fintype.card J - 1 := by simp [S]
    rw [cnt]
    intro u ok k cost
    obtain ⟨b,le,rep⟩ := read_scale (show Readable c k u from ⟨k,le_rfl,cost⟩) (-1)
    exact (hard (fun z => u z * (-1)) (fun z bad => by simp [ok z bad]) b rep).trans_le le
  obtain ⟨k,hk,all⟩ := ChoiceTree.resists a S neg eq resistant
  exact ⟨k,(mem_erase.mp hk).1,all⟩

variable [Fintype Q]

def LeafSource (f : Atom d t → Ports Q d → K) (m h p L : ℕ) : Prop :=
  let w := Fintype.card Q
  ∃ i, ∀ c, Fits i c → c 0 = true → m ≤ (boundary c d).card →
    ∃ j, i ≠ j ∧ Unfillable (f i * f j) c (w ^ leafExponent (p+h) L) ∧
      ∀ T : ChoiceTree, T.leaves ≤ L → accepts (Fits j) T →
        ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ v, directions c T v →
          Unfillable (f k) v (w^h) ∧ ∀ u, Fits k u → h < transfer d v u

theorem leaf_source {f : Atom d t → Ports Q d → K} (a : Q) (pure : Pure f)
    (quiet : ∀ z, Off z → ∑ k, f k z = 0) (wide : 9 ≤ Fintype.card Q)
    (few : Fintype.card (Atom d t) ≤ Fintype.card Q ^ p)
    (source : UnfillableSource f m (Fintype.card Q ^ leafExponent (p+h) L)) :
    LeafSource f m h p L := by
  obtain ⟨i,hi⟩ := source
  refine ⟨i,fun c fits root large => ?_⟩
  obtain ⟨j,ij,hard⟩ := hi c fits root large
  refine ⟨j,ij,hard,fun T size allowed => ?_⟩
  have first := forget_source (pure i c fits) hard
  have gap := leaf_scale wide few h size
  obtain ⟨k,kj,all⟩ := leaf_partner (n := Fintype.card Q ^ h) (j := j) a quiet
    (accepts_mono allowed (fun e he => pure j e he)) (fun u ok b cost => gap.trans_lt (first u ok b cost))
  have pos : 0 < Fintype.card Q := by omega
  have far (v) (hv : directions c T v) (u) (hu : Fits k u) : h < transfer d v u :=
    lt_of_not_ge fun le => ((unfillable_both (all v hv)).1 _ (move_one a v (pure k u hu))).not_ge
      (Nat.pow_le_pow_right pos le)
  have ki : k ≠ i := by
    rintro rfl
    exact (Nat.one_le_pow h _ pos).not_gt
      ((unfillable_both (all c (ChoiceTree.base c T))).1 1 (pure _ c fits))
  exact ⟨k,ki,kj,fun v hv => ⟨all v hv,far v hv⟩⟩

theorem leaf_labels {f : Atom d t → Ports Q d → K} (source : LeafSource f m h p L) :
    ∃ i, ∀ c, Fits i c → c 0 = true → m ≤ (boundary c d).card →
      ∃ j, i ≠ j ∧ Unfillable (f i * f j) c (Fintype.card Q ^ leafExponent (p+h) L) ∧
        ∀ (B : Type) [Fintype B], Fintype.card B ≤ L → ∀ label : ℕ → B,
          (∀ b : B → Bool, Fits j (b ∘ label)) →
          ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ b : B → Bool, let v := turnCut c (b ∘ label)
            Unfillable (f k) v (Fintype.card Q ^ h) ∧ ∀ u, Fits k u → h < transfer d v u := by
  obtain ⟨i,hi⟩ := source
  refine ⟨i,fun c fits root large => ?_⟩
  obtain ⟨j,ij,hard,all⟩ := hi c fits root large
  refine ⟨j,ij,hard,fun B inst size label ok => ?_⟩
  obtain ⟨T,cnt,allowed,rows⟩ := label_tree label c ok
  obtain ⟨k,ki,kj,hk⟩ := all T (cnt.trans_le size) allowed
  exact ⟨k,ki,kj,fun b => hk _ (rows b)⟩

def LeafTable (K : Type) [Field K] (d m h p L t : ℕ) (a b : Q) : Prop :=
  (∃ c, WideAt d m t c) ∧
  ∃ f : Atom d t → Ports Q d → K, Pure f ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, f i z) ∧
    LeafSource f m h p L

theorem collapse_leaf_table (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ L h d W : ℕ, let p := 8*k+1; let m := p*3+(leafExponent (p+h) L*12+1)+1
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ allowance d t < w^p ∧
          ∀ a b : Fin w, LeafTable K d m h p L t a b := by
  obtain ⟨k,all⟩ := collapse_unfillable small
  refine ⟨k,fun L h d W hd long => ?_⟩
  obtain ⟨w,t,wide,few,tab⟩ := all (leafExponent (8*k+1+h) L) d (W+8) hd long
  refine ⟨w,t,by omega,few,fun a b => ?_⟩
  obtain ⟨cuts,f,pure,eq,source⟩ := tab a b
  refine ⟨cuts,f,pure,eq,leaf_source a pure ?_ ?_ ?_ source⟩
  · intro z bad
    rw [← eq,diagonal_input,ite_eq_right bad]
  · rw [Fintype.card_fin]; omega
  · rw [Fintype.card_fin]; exact ((atom_count d t).trans_lt few).le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
