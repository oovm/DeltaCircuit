import DeltaCircuitAlgebraicComplexity.ValiantSweepJoint

/-! The same anchor works for all its allowed cuts. If there is no
single partner passing both tests, the two witnesses must be different,
and the full-cost partner has a small common quotient with the anchor. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {a b : Q} {d m h t : ℕ}

def SplitTest (g : Atom d t → Ports Q d → K) (i : Atom d t) (c : Side) (m n : ℕ) : Prop :=
  (∃ j, i ≠ j ∧ Expensive (g i * g j) c n ∧ Expensive (wrongPart (g i * g j)) c n) ∨
  ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    Expensive (g i * g j) c n ∧ ¬ Expensive (wrongPart (g i * g j)) c n ∧
    Expensive (wrongPart (g i * g k)) c n ∧ ¬ Expensive (g i * g k) c n ∧
    (readCost n + 1) * Fintype.card Q ^ (d-m) < (live line (g i * g j)).card ∧
    (∀ e, Fits i e → Fits j e → (boundary e d).card < m) ∧ JointLabels i j m

def SplitTable (K : Type) [Field K] (d m h t : ℕ) (a b : Q) : Prop :=
  ∃ (g : Atom d t → Ports Q d → K) (i : Atom d t), Pure g ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z) ∧
    (∃ c, Fits i c ∧ c 0 = true ∧ m ≤ (boundary c d).card) ∧
    ∀ c, Fits i c → c 0 = true → m ≤ (boundary c d).card →
      SplitTest g i c m (Fintype.card Q ^ h)

theorem formula_split [DecidableEq Q]
    (small : Formula (entry K (List.range (d+1)) a b) (2^t))
    (long : 2^m < 2*(d+1)) (hd : m ≤ d)
    (few : allowance d t ^ 2 * (Fintype.card Q ^ h + (readCost (Fintype.card Q ^ h) + 1)) <
      Fintype.card Q ^ m) :
    SplitTable K d m h t a b := by
  obtain ⟨g,pure,eq⟩ := atom_expansion (products_of_formula List.nodup_range (by simp) small)
  have bound := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (atom_count d t) 2)).trans_lt few
  obtain ⟨i,rich⟩ := broad_term eq hd bound
  obtain ⟨u,hu,root⟩ := oriented t long
  refine ⟨g,i,pure,eq,⟨u i.1,(hu i.1).1,root _,?_⟩,?_⟩
  · rw [← across_card]
    exact (hu i.1).2
  intro c ok start large
  let n := Fintype.card Q ^ h
  let l := readCost n + 1
  let B := l * Fintype.card Q ^ (d-m)
  have strong : ∃ j, Resists (g i * g j) c n B := by
    by_contra! bad
    unfold Resists Expensive at bad
    push Not at bad
    choose f off edits r cost cap using bad
    exact rich.not_ge (completion_bound (g i) f eq start large off edits cost cap)
  obtain ⟨j,res⟩ := strong
  have full := unchanged_high res
  have ij := (partner_far a pure ok full).1
  unfold SplitTest
  apply or_iff_not_imp_left.mpr
  intro no
  have cheap : ¬ Expensive (wrongPart (g i * g j)) c n := fun r => no ⟨j,ij,full,r⟩
  have narrow := (common_or_small (m := m) a pure start large res).resolve_left cheap
  let _ : Nonempty Q := ⟨a⟩
  have pos : 1 ≤ n := Nat.one_le_pow h _ Fintype.card_pos
  have reduced := (Nat.mul_le_mul_right (Fintype.card Q ^ (d-m))
    (Nat.mul_le_mul_left (Fintype.card (Atom d t)) (Nat.le_add_right n l))).trans_lt rich
  obtain ⟨k,ik,wrong⟩ := shared_wrong eq start large (pure i c ok) pos reduced
  exact ⟨j,k,ij,ik,fun same => cheap (same.symm ▸ wrong),full,cheap,wrong,
    fun r => no ⟨k,ik,r,wrong⟩,narrow⟩

theorem collapse_split (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ h d W : ℕ, let p := 8*k+1; let m := p*2+(h*4+1)
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ allowance d t < w^p ∧
          ∀ a b : Fin w, SplitTable K d m h t a b := by
  obtain ⟨_,A,k,form⟩ := Chain.collapse small (Path.family_in_vbp K)
  refine ⟨k,fun h d W hd long => ?_⟩
  obtain ⟨w,t,wide,fit,few⟩ := Live.scale A k d (8*k+1) (W+3)
  rw [Nat.choose_self,mul_one] at few
  refine ⟨w,t,by omega,few,fun a b => ?_⟩
  obtain ⟨_,tr,cost⟩ := Path.project_formula (branch K (List.range (d+1)) a b) (form _)
  have bound : Formula (entry K (List.range (d+1)) a b) (2^t) := ⟨_,tr,cost.trans fit⟩
  apply formula_split bound long hd
  rw [Fintype.card_fin,pow_add w ((8*k+1)*2),pow_mul w (8*k+1) 2]
  exact (Nat.mul_le_mul_left _ (read_power (w := w) (by omega) h)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left few (by decide)) (pow_pos (by omega) _))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
