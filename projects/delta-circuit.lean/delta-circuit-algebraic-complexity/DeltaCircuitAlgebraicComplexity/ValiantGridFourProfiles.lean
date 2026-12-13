import DeltaCircuitAlgebraicComplexity.ValiantGridPairBudget

/-! The two light and two crossed supplies are chosen before either
orientation or weight. Each has its own cut of rank at most four. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K] {c : ℝ}

def fourCuts (i j : Fin d) : Bool ⊕ Bool → Arena d → ℝ :=
  Sum.elim (routeCut i j) (fun b => isolateTip (if b then j else i))

theorem light_labels (K : Type) [Field K] (i j : Fin d) (σ : Fin d → Bool)
    {m a b : ℕ} (lo : a ≤ 2*m) (hi : b ≤ 3*m) (h : Arena d → ℝ) (t : ℝ) :
    2^a * 2^b ≤ (wireLabels i (σ i) h t ^ a * wireLabels j (σ j) h t ^ b) *
      (levelRank h t (demand K i)^2 * levelRank h t (demand K j)^3)^m := by
  rw [mul_pow,← pow_mul,← pow_mul,mul_mul_mul_comm]
  exact Nat.mul_le_mul (labels_direct K i (σ i) h t lo) (labels_direct K j (σ j) h t hi)

theorem four_profiles (K : Type) [Field K] (hc : 0 < c) (hd : 3 ≤ d)
    (i j : Fin d) (ne : i ≠ j) :
    ∃ z : Bool ⊕ Bool → Format (Arena d) K,
      (∀ a, ∃ p, Stock d K c (z a) p ∧ p < (Real.exp (2/c)^2)^3) ∧
      (∀ a, levelRank (fourCuts i j a) 1 (z a) ≤ 2^2) ∧
      ∀ (σ : Fin d → Bool) (m u v : ℕ), u ≤ 3*m → v ≤ 3*m → ∃ a, ∀ h t,
        2^u * 2^v ≤ (wireLabels i (σ i) h t ^ u * wireLabels j (σ j) h t ^ v) *
          levelRank h t (z a) ^ m := by
  obtain ⟨x,p,bx,px,rx⟩ := light_pair K hc i j
  obtain ⟨y,q,by',py,ry⟩ := light_pair K hc j i
  choose z r bz pz rz cap using heavy_pair K hc hd i j ne
  refine ⟨Sum.elim z (fun b => if b then y else x),?_,?_,?_⟩
  · rintro (b | (_ | _))
    · exact ⟨_,bz b,pz b⟩
    · exact ⟨_,bx,px⟩
    · exact ⟨_,by',py⟩
  · rintro (b | (_ | _))
    · exact rz b
    · change levelRank (isolateTip i) 1 x ≤ _
      rw [rx,demand_crossing K _ _ i true,demand_crossing K _ _ j true]
      simp [isolateTip,tipAt,crossing,ne.symm]
    · change levelRank (isolateTip j) 1 y ≤ _
      rw [ry,demand_crossing K _ _ j true,demand_crossing K _ _ i true]
      simp [isolateTip,tipAt,crossing,ne]
  · intro σ m u v hu hv
    by_cases low : u ≤ 2*m
    · refine ⟨.inr false,fun h t => ?_⟩
      have aux := light_labels K i j σ low hv h t
      rw [← rx] at aux
      exact aux
    by_cases small : v ≤ 2*m
    · refine ⟨.inr true,fun h t => ?_⟩
      have aux := light_labels K j i σ small hu h t
      rw [← ry,mul_comm (2^v),mul_comm (wireLabels j (σ j) h t ^ v)] at aux
      exact aux
    exact ⟨.inl (routeSide i j σ),cap _ σ rfl m u v (by omega) hu (by omega) hv⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
