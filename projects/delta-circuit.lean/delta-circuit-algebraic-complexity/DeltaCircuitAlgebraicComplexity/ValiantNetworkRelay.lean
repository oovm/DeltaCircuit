import DeltaCircuitAlgebraicComplexity.ValiantCutRigidity

/-! Matching the two labels at an intermediate site realizes a direct
wire. This gives a triangle inequality for every local monotone cost. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Terminal
variable {d : ℕ} {A K : Type} [Field K]

def relay (a : A) (i j k t : Site d) (z : A × A) (b : A) : Prop :=
  (t = j → z.1 = z.2) ∧ b = if t = i then z.1 else if t = k then z.2 else a

theorem relay_iff (a : A) (i j k : Site d) (r s : A) (y : Site d → A) :
    (∀ t, relay a i j k t (pair (wire a i j) (wire a j k) (r,s) t) (y t)) ↔
      r = s ∧ wire a i k r = y := by
  have ends (t : Site d) :
      (if t = i then wire a i j r t else if t = k then wire a j k r t else a) =
        wire a i k r t := by
    by_cases hi : t = i <;> by_cases hk : t = k <;> simp [wire, share, hi, hk]
    grind
  constructor
  · intro h
    have eq : r = s := by simpa [pair, wire, share] using (h j).1 rfl
    subst s
    exact ⟨rfl, funext fun t => (ends t).symm.trans (h t).2.symm⟩
  · rintro ⟨rfl, rfl⟩ t
    refine ⟨?_, (ends t).symm⟩
    rintro rfl
    simp [pair, wire, share]

variable [Fintype A]

theorem wire_relay (K : Type) [Field K] (a : A) (i j k : Site d) :
    Restricts (tensor (array K (wire a i j)) (array K (wire a j k)))
      (array K (wire a i k)) := by
  classical
  refine ⟨fun t z b => if relay a i j k t z b then 1 else 0, ?_⟩
  funext y
  rw [← array_pair, action_array, Fintype.sum_prod_type]
  simp_rw [Fintype.prod_ite_zero, relay_iff, Finset.prod_const_one]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

def Cost.distance (P : Cost (Site d) K) (a : A) (i j : Site d) : ℝ :=
  P.val (array K (wire a i j))

theorem Cost.triangle (P : Cost (Site d) K) (a : A) (i j k : Site d) :
    P.distance a i k ≤ P.distance a i j + P.distance a j k :=
  (P.mono (wire_relay K a i j k)).trans (P.pair_le _ _)

theorem Cost.symm (P : Cost (Site d) K) (a : A) (i j : Site d) :
    P.distance a i j = P.distance a j i := by
  have eq : wire a i j = wire a j i := by
    unfold wire
    exact congrArg (share a) (funext fun _ => propext or_comm)
  rw [distance, distance, eq]

theorem Cost.via_hub (P : Cost (Site d) K) (a : A) (i j : Fin (d+1)) :
    P.distance a (.inl i) (.inl j) ≤ P.val (array K (hub d a)) := by
  apply P.mono
  refine relabel K (hub d a) (wire a (.inl i) (.inl j))
    (fun t b => wire a (.inl i) (.inl j) b t) ?_
  rintro r (k | p)
  · rw [hub_slot]
  · simp [wire, share]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
