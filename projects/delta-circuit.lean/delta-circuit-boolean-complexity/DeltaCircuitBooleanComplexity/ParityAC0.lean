import DeltaCircuitBooleanComplexity.SwitchingLemmaLayer

/-!
A depth-three step towards PARITY versus AC⁰. A common restriction simplifies
every DNF, but one rejected child must still distinguish all free neighbours.
-/

namespace DeltaCircuit.BooleanComplexity

variable {n ℓ w : Nat}

/-- At a fixed input a new query can distinguish at most one new bit flip. -/
theorem DecisionTree.sensitivity_le_height (tree : DecisionTree n) (x : Fin n → Bool)
    (s : Finset (Fin n)) (sensitive : ∀ i ∈ s,
      tree.evaluate (flipInput x i) ≠ tree.evaluate x) :
    s.card ≤ tree.height := by
  induction tree generalizing s with
  | leaf b =>
    have empty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun i hi => sensitive i hi rfl)
    simp [empty]
  | node j zero one ih₀ ih₁ =>
    have card : s.card ≤ (s.erase j).card + 1 := by
      by_cases h : j ∈ s
      · rw [Finset.card_erase_of_mem h]; omega
      · simp [Finset.erase_eq_of_notMem h]
    rw [height_node]
    cases h : x j with
    | false =>
      have b := ih₀ (s.erase j) (by
        intro i hi
        obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
        simpa [flipInput_other x (Ne.symm ne), h] using sensitive i mem)
      omega
    | true =>
      have b := ih₁ (s.erase j) (by
        intro i hi
        obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
        simpa [flipInput_other x (Ne.symm ne), h] using sensitive i mem)
      omega

theorem RandomRestriction.parity_flip_free (ρ : RandomRestriction n) (x : Fin n → Bool)
    {i : Fin n} (hi : i ∈ ρ.free) :
    parity n (ρ.extend (flipInput x i)) = !(parity n (ρ.extend x)) := by
  have same : ρ.extend (flipInput x i) = flipInput (ρ.extend x) i := by
    funext j
    by_cases eq : j = i
    · subst j; simp [extend, hi]
    · simp [extend, flipInput, eq]
  rw [same, parity_flip]

/-- A conjunction of width-w DNFs computing PARITY needs many children.
All terms must use distinct variables internally, not across different terms. -/
theorem parity_depth_three_lower_bound {ι : Type} [Fintype ι] (family : ι → Dnf n)
    (width : ∀ i, ∀ t ∈ family i, t.length ≤ w)
    (nodup : ∀ i, (family i).TermsNodup)
    (computes : ∀ x, (∀ i, (family i).evaluate x = true) ↔ parity n x = true)
    (positive : 0 < ℓ) (hn : ℓ < n) :
    (n - ℓ) ^ ℓ ≤ Fintype.card ι * (8 * w * ℓ) ^ ℓ := by
  classical
  by_contra! small
  obtain ⟨ρ, good⟩ := exists_good_layer family width nodup (le_refl ℓ) hn small
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (ρ.property.2.symm ▸ positive : 0 < ρ.val.free.card)
  obtain ⟨x, rejected⟩ : ∃ x, parity n (ρ.val.extend x) = false := by
    let z : Fin n → Bool := fun _ => false
    cases hz : parity n (ρ.val.extend z) with
    | false => exact ⟨z, hz⟩
    | true => exact ⟨flipInput z j, by rw [ρ.val.parity_flip_free z hj, hz]; rfl⟩
  have fails : ¬ ∀ i, (family i).evaluate (ρ.val.extend x) = true := by
    rw [computes, rejected]
    decide
  obtain ⟨i, failsAt⟩ := not_forall.mp fails
  let tree := DecisionTree.fullTree (Dnf.restrict ρ.val (family i))
  have eval (y : Fin n → Bool) : tree.evaluate y = (family i).evaluate (ρ.val.extend y) := by
    rw [DecisionTree.fullTree_evaluate, Dnf.restrict_evaluate]
  apply good i
  change ℓ ≤ tree.height
  rw [← ρ.property.2]
  apply tree.sensitivity_le_height x
  intro k hk
  have allPass := (computes (ρ.val.extend (flipInput x k))).mpr
    (by rw [ρ.val.parity_flip_free x hk, rejected]; rfl)
  rw [eval, eval, allPass i]
  exact Ne.symm failsAt

/-- Keeping ℓ free positions with (16w + 1)ℓ ≤ n gives an exponential
lower bound in ℓ for the number of DNF children of the top conjunction. -/
theorem parity_depth_three_exp {ι : Type} [Fintype ι] (family : ι → Dnf n)
    (width : ∀ i, ∀ t ∈ family i, t.length ≤ w)
    (nodup : ∀ i, (family i).TermsNodup)
    (computes : ∀ x, (∀ i, (family i).evaluate x = true) ↔ parity n x = true)
    (hw : 0 < w) (positive : 0 < ℓ) (size : (16 * w + 1) * ℓ ≤ n) :
    2 ^ ℓ ≤ Fintype.card ι := by
  have pos : 0 < 8 * w * ℓ := Nat.mul_pos (Nat.mul_pos (by decide) hw) positive
  have room : 2 * (8 * w * ℓ) + ℓ ≤ n := by
    rw [Nat.add_mul, Nat.one_mul] at size
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact size
  have hn : ℓ < n := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := ℓ) pos)
  rw [← mul_pow]
  exact le_trans (Nat.pow_le_pow_left (by omega : 2 * (8 * w * ℓ) ≤ n - ℓ) ℓ)
    (parity_depth_three_lower_bound family width nodup computes positive hn)

end DeltaCircuit.BooleanComplexity
