import DeltaCircuitAlgebraicComplexity.ValiantCutMixtureObstruction

/-! A shared label can be changed by any bijection, including at sites
which only see the padding symbol. Packing w independent shared bits
then gives its exact cost, also for the singleton alphabet. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Mixed Terminal Placement Placement.Directions

variable {I A B K : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]

theorem share_restricts (K : Type) [Field K] (S : I → Prop) (a : A) (b : B) (e : A ≃ B) :
    Restricts (array K (share a S)) (array K (share b S)) := by
  classical
  have eq : array K (share b S) = series K (fun r => share b S (e r)) := by
    funext y
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  rw [eq]
  refine relabel K (share a S) (fun r => share b S (e r))
    (fun i x => if S i then e x else b) ?_
  intro r i
  by_cases h : S i <;> simp [share, h]

theorem Cost.share_equiv (P : Cost I K) (S : I → Prop) (a : A) (b : B) (e : A ≃ B) :
    P.val (array K (share a S)) = P.val (array K (share b S)) :=
  le_antisymm (P.mono (share_restricts K S b a e.symm)) (P.mono (share_restricts K S a b e))

theorem Cost.share_bits (P : Cost I K) {S : I → Prop} (hs : ∃ i, S i)
    (w : ℕ) (a : Fin (2^w)) :
    P.val (array K (share a S)) = w * P.val (array K (share false S)) := by
  let e : Fin (2^w) ≃ (Fin w → Bool) := Fintype.equivOfCardEq (by simp)
  let f (_ : Fin w) := share false S
  have pack_eq : pack f = share (fun _ : Fin w => false) S := by
    funext x i j
    by_cases h : S i <;> simp [pack, f, share, h]
  have eq := array_pack (K := K) f
  rw [pack_eq] at eq
  have nz := Cut.share_ne K (fun _ : Fin w => false) hs
  rw [eq] at nz
  rw [P.share_equiv S a (fun _ => false) e, eq, P.bundle_add _ nz]
  simp [f]

variable {d w : ℕ}

theorem Cost.wire_bits (P : Cost (Site d) K) (a : Fin (2^w)) (i j : Site d) :
    P.distance a i j = w * P.distance false i j :=
  P.share_bits (S := fun k => k = i ∨ k = j) ⟨i,Or.inl rfl⟩ w a

theorem calibration_of_bits {P : Cost (Site d) K} {z : ℕ → ℕ → ℤ} {u : ℝ}
    (D : ∀ t : Profile ℕ, (∀ i ∈ t.slots, i ≤ d) →
      P.val (array K (share false (members d t))) ≤ u * width d z t)
    (L : ∀ p : Port d, P.distance false (.inl (endpoint p)) (.inr p) ≤ lengthAt d z u p)
    (w : ℕ) : Calibration P w z u where
  diagonal j t fits := by
    obtain ⟨i, hi⟩ := slot_nonempty t
    have mem := List.mem_toFinset.mp hi
    have hs : ∃ i, members d t i := ⟨.inl ⟨i, Nat.lt_succ_of_le (fits i mem)⟩, mem⟩
    rw [P.share_bits hs j]
    exact (mul_le_mul_of_nonneg_left (D t fits) (Nat.cast_nonneg j)).trans_eq (by ring)
  link a p := (P.wire_bits a _ _).le.trans (mul_le_mul_of_nonneg_left (L p) (Nat.cast_nonneg w))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
