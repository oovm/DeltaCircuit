import DeltaCircuitAlgebraicComplexity.ValiantGridWireLabels

/-! Choose the number of live copies of each coordinate independently.
The matrix and its rank allocation are fixed before any cuts are given. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d N : ℕ} {K I : Type} [Field K] [Fintype I] {z : I → Format (Arena d) K}

theorem one_layer (K : Type) [Field K] (σ : Fin d → Bool) (a : Fin d → ℕ)
    (small : ∀ i, a i ≤ 1) (l : List (Fin d)) (nd : l.Nodup) :
    LabelProbe (block K l) (2^(∑ i ∈ l.toFinset, a i))
      (∏ i ∈ l.toFinset, (wireLabels i (σ i))^(a i)) := by
  induction l with
  | nil => simpa [block] using label_unit d K
  | cons i l ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    have head : LabelProbe (demand K i) (2^(a i)) ((wireLabels i (σ i))^(a i)) := by
      rcases Nat.eq_zero_or_pos (a i) with e|e
      · rw [e,pow_zero,pow_zero]; exact label_pin K i
      · rw [le_antisymm (small i) e,pow_one,pow_one]; exact label_wire K i (σ i)
    have hi : i ∉ l.toFinset := by simpa
    rw [block,List.toFinset_cons,Finset.sum_insert hi,Finset.prod_insert hi,pow_add]
    exact head.pair (ih tail)

theorem weighted_probe (K : Type) [Field K] (σ : Fin d → Bool) (w : Fin d → ℕ)
    (bound : ∀ i, w i ≤ N) :
    LabelProbe (copies (fullBlock d K) N) (2^(∑ i, w i))
      (∏ i, (wireLabels i (σ i))^(w i)) := by
  induction N generalizing w with
  | zero =>
    have eq : w = fun _ => 0 := funext fun i => Nat.eq_zero_of_le_zero (bound i)
    rw [eq]
    simpa [copies] using label_unit d K
  | succ n ih =>
    let a := fun i => min 1 (w i)
    let b := fun i => w i - 1
    have add (i) : w i = a i + b i := by unfold a b; omega
    have lo (i) : b i ≤ n := Nat.sub_le_iff_le_add.mpr (bound i)
    have hi := one_layer K σ a (fun _ => min_le_left _ _) (List.finRange d)
      (List.nodup_finRange d)
    have all : (List.finRange d).toFinset = Finset.univ := by ext i; simp
    rw [all] at hi
    have dim : (∑ i, w i) = ∑ i, (a i + b i) := Finset.sum_congr rfl fun i _ => add i
    have cost : (∏ i, wireLabels i (σ i) ^ w i) =
        ∏ i, wireLabels i (σ i) ^ a i * wireLabels i (σ i) ^ b i := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← pow_add,← add]
    rw [dim,Finset.sum_add_distrib,pow_add,cost,Finset.prod_mul_distrib]
    exact hi.pair (ih b lo)

theorem FromFamily.weighted_allocation (f : FromFamily (copies (fullBlock d K) N) z)
    (σ : Fin d → Bool) (w : Fin d → ℕ) (bound : ∀ i, w i ≤ N) :
    ∃ r : I → ℕ, 2^(∑ i, w i) ≤ ∑ a, r a ∧ ∀ a h t,
      r a ≤ (∏ i, (wireLabels i (σ i) h t)^(w i)) * levelRank h t (z a) := by
  obtain ⟨r,total,le⟩ := (weighted_probe K σ w bound).allocation f
  exact ⟨r,total,fun a h t => by simpa only [Finset.prod_apply,Pi.pow_apply] using le a h t⟩

theorem FromFamily.weighted_sum (f : FromFamily (copies (fullBlock d K) N) z)
    (σ : Fin d → Bool) (w : Fin d → ℕ) (bound : ∀ i, w i ≤ N)
    (g : I → Arena d → ℝ) (u : I → ℝ) :
    2^(∑ i, w i) ≤ ∑ a, (∏ i, (wireLabels i (σ i) (g a) (u a))^(w i)) *
      levelRank (g a) (u a) (z a) := by
  obtain ⟨r,total,le⟩ := f.weighted_allocation σ w bound
  exact total.trans (Finset.sum_le_sum fun a _ => le a _ _)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
