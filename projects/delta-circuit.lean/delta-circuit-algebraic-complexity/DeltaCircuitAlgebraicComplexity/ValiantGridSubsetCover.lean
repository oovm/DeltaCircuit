import DeltaCircuitAlgebraicComplexity.ValiantGridMissingWire

/-! Two crossed stocks handle the full set. A separate missing-wire
stock handles each proper subset avoiding its omitted coordinate. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K I : Type} [Field K] {c : ℝ}

def SubsetCover (z : I → Format (Arena d) K) (N : ℕ) : Prop :=
  ∀ (s : Finset (Fin d)) (σ : Fin d → Bool), ∃ a, ∀ h t,
    exposes s σ h t → 2^(s.card*N) ≤ levelRank h t (z a)

def mixedCut (i j : Fin d) : Bool ⊕ Fin d → Arena d → ℝ :=
  Sum.elim (routeCut i j) isolateTip

theorem subset_example (K : Type) [Field K] (hc : 0 < c) (hd : 3 ≤ d)
    (i j : Fin d) (ne : i ≠ j) :
    ∃ r : ℝ, 0 < r ∧ r < Real.exp (2/c)^d ∧ ∀ N : ℕ,
      ∃ z : Bool ⊕ Fin d → Format (Arena d) K,
        (∀ a, ∃ q, Stock d K c (z a) q ∧ q ≤ r^N) ∧ SubsetCover z N ∧
        ∀ a, levelRank (mixedCut i j a) 1 (z a) = 1 := by
  choose x p xs xp xo xc using cheap_cross_block K hc hd i j ne
  choose y q ys yp yo yc using missing_wire (d := d) K hc
  let v := Sum.elim x y
  let price := Sum.elim p q
  have stock (a : Bool ⊕ Fin d) : Stock d K c (v a) (price a) := by
    cases a with
    | inl b => exact xs b
    | inr e => exact ys e
  have cheap (a : Bool ⊕ Fin d) : price a < Real.exp (2/c)^d := by
    cases a with
    | inl b => exact xp b
    | inr e => exact yp e
  obtain ⟨a,_,high⟩ := Finset.exists_max_image Finset.univ price Finset.univ_nonempty
  refine ⟨price a,(stock a).pos,cheap a,?_⟩
  intro N
  choose z buy rank using fun u => (stock u).profile_power N
  refine ⟨z,fun u => ⟨_,buy u,pow_le_pow_left₀ (stock u).pos.le
    (high u (Finset.mem_univ _)) N⟩,?_,?_⟩
  · intro s σ
    by_cases all : ∀ e, e ∈ s
    · refine ⟨.inl (routeSide i j σ),?_⟩
      intro h t ex
      have al : Aligned σ h t := fun e _ => (ex e (all e)).1
      have cap := xc (routeSide i j σ) σ rfl h t al
      rw [one_mul] at cap
      have le := block_exposes K (List.finRange d) (List.nodup_finRange d) s σ ex
      have eq : (List.finRange d).toFinset ∩ s = s := by ext e; simp
      rw [eq] at le
      rw [rank,pow_mul]
      exact Nat.pow_le_pow_left (le.trans cap) N
    · push Not at all
      obtain ⟨e,he⟩ := all
      refine ⟨.inr e,fun h t ex => ?_⟩
      rw [rank,pow_mul]
      exact Nat.pow_le_pow_left (yc e s he σ h t ex) N
  · intro u
    have one : levelRank (mixedCut i j u) 1 (v u) = 1 := by
      cases u with
      | inl b => exact xo b
      | inr e => exact yo e
    rw [rank,one,one_pow]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
