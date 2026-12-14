import DeltaCircuitAlgebraicComplexity.ValiantSweepTurnPartner

/-! One source for all wide cuts, then one hard atom for every
secondary reading. Only the last partner may depend on that reading. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {K Q : Type} [Field K] [Fintype Q] {d m h t p : ℕ}

theorem turn_scale {w G : ℕ} (wide : 9 ≤ w) (few : G ≤ w^p) (h : ℕ) :
    probeBudget ((G-1)*w^h) ≤ w^((p+h)*2+1) := by
  have le := Nat.mul_le_mul_right (w^h) ((Nat.sub_le G 1).trans few)
  rw [← pow_add] at le
  rw [pow_succ,pow_mul]
  refine le_trans ?_ (Nat.mul_le_mul_left _ wide)
  unfold probeBudget
  calc
    _ ≤ (w^(p+h)+(w^(p+h)+w^(p+h))) * (w^(p+h)+(w^(p+h)+w^(p+h))) := by gcongr
    _ = _ := by ring

def TurnSource (f : Atom d t → Ports Q d → K) (m h p : ℕ) : Prop :=
  let w := Fintype.card Q
  ∃ i, ∀ c, Fits i c → c 0 = true → m ≤ (boundary c d).card →
    ∃ j, i ≠ j ∧ Unfillable (f i * f j) c (w^((p+h)*2+1)) ∧
      ∀ e, Fits j e → ∃ k, k ≠ i ∧ k ≠ j ∧ Unfillable (f k) c (w^h) ∧
        Expensive (f k) (turnCut c e) (w^h) ∧
        ∀ u, Fits k u → h < transfer d c u ∧ h < transfer d (turnCut c e) u

theorem turn_source {f : Atom d t → Ports Q d → K} (a : Q) (pure : Pure f)
    (quiet : ∀ z, Off z → ∑ k, f k z = 0) (wide : 9 ≤ Fintype.card Q)
    (few : Fintype.card (Atom d t) ≤ Fintype.card Q ^ p)
    (source : UnfillableSource f m (Fintype.card Q ^ ((p+h)*2+1))) :
    TurnSource f m h p := by
  obtain ⟨i,hi⟩ := source
  refine ⟨i,fun c fits root large => ?_⟩
  obtain ⟨j,ij,hard⟩ := hi c fits root large
  refine ⟨j,ij,hard,fun e he => ?_⟩
  have first := forget_source (pure i c fits) hard
  have gap := turn_scale wide few h
  obtain ⟨k,kj,unfill,exp⟩ := turn_partner (n := Fintype.card Q ^ h) a quiet (pure j e he)
    (fun u ok r cost => gap.trans_lt (first u ok r cost))
  have full := (unfillable_both unfill).1
  have pos : 0 < Fintype.card Q := by omega
  have ki : k ≠ i := by
    rintro rfl
    exact (Nat.one_le_pow h _ pos).not_gt (full 1 (pure _ c fits))
  refine ⟨k,ki,kj,unfill,exp,fun u hu => ?_⟩
  have far (v) (high : Expensive (f k) v (Fintype.card Q ^ h)) : h < transfer d v u :=
    lt_of_not_ge fun le => (high _ (move_one a v (pure k u hu))).not_ge
      (Nat.pow_le_pow_right pos le)
  exact ⟨far _ full,far _ exp⟩

def TurnTable (K : Type) [Field K] (d m h p t : ℕ) (a b : Q) : Prop :=
  (∃ c, WideAt d m t c) ∧
  ∃ f : Atom d t → Ports Q d → K, Pure f ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, f i z) ∧
    TurnSource f m h p

theorem collapse_turn_table (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ h d W : ℕ, let p := 8*k+1; let m := p*3+(((p+h)*2+1)*12+1)+1
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ allowance d t < w^p ∧ ∀ a b : Fin w, TurnTable K d m h p t a b := by
  obtain ⟨k,all⟩ := collapse_unfillable small
  refine ⟨k,fun h d W hd long => ?_⟩
  obtain ⟨w,t,wide,few,tab⟩ := all ((8*k+1+h)*2+1) d (W+8) hd long
  refine ⟨w,t,by omega,few,fun a b => ?_⟩
  obtain ⟨cuts,f,pure,eq,source⟩ := tab a b
  refine ⟨cuts,f,pure,eq,turn_source a pure ?_ ?_ ?_ source⟩
  · intro z bad
    rw [← eq,diagonal_input,ite_eq_right bad]
  · rw [Fintype.card_fin]; omega
  · rw [Fintype.card_fin]; exact ((atom_count d t).trans_lt few).le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
