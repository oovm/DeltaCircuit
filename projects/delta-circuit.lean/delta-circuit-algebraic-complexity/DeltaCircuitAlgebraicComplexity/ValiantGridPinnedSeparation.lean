import DeltaCircuitAlgebraicComplexity.ValiantGridPinnedRank

/-! The very same two stocks that pass every orientation test fail
the pinned test on one pair. No choice of local decoders can repair this. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d N : ℕ} {K : Type} [Field K] {c : ℝ}

theorem pinned_exclusion (hN : 2 ≤ N) (e : Fin d)
    (z : Bool → Format (Arena d) K) (g : Bool → Arena d → ℝ)
    (face : ∀ b, Faces (g b) 1 e true)
    (one : ∀ b, levelRank (g b) 1 (z b) = 1) :
    ¬FromFamily (copies (fullBlock d K) N) z := by
  intro f
  have bound := f.single_exposed e true g (fun _ => 1) face
  simp only [one,Finset.sum_const,Finset.card_univ,Fintype.card_bool,smul_eq_mul,mul_one] at bound
  have low : (2:ℕ)^2 ≤ 2^N := Nat.pow_le_pow_right (by decide) hN
  exact (by decide : ¬ (2:ℕ)^2 ≤ 2) (low.trans bound)

theorem pinned_separation (K : Type) [Field K] (hc : 0 < c) (hd : 3 ≤ d) :
    ∃ r : ℝ, 0 < r ∧ r < Real.exp (2/c)^d ∧ ∀ N : ℕ, 2 ≤ N →
      ∃ w : Bool → Format (Arena d) K,
        (∀ b, ∃ q, Stock d K c (w b) q ∧ q ≤ r^N) ∧
        (∀ σ, ∃ b, Handles σ (w b) (copies (fullBlock d K) N) 1) ∧
        ¬FromFamily (copies (fullBlock d K) N) w := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have ne : i ≠ j := by intro e; have a := congrArg Fin.val e; simp [i,j] at a
  choose u q stock price one covers using cheap_cross_block K hc hd i j ne
  refine ⟨max (q false) (q true),(stock false).pos.trans_le (le_max_left _ _),
    max_lt (price false) (price true),?_⟩
  intro N hN
  choose w buy eq using fun b => (stock b).profile_power N
  refine ⟨w,fun b => ⟨_,buy b,?_⟩,?_,?_⟩
  · apply pow_le_pow_left₀ (stock b).pos.le
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro σ
    refine ⟨routeSide i j σ,fun h t al => ?_⟩
    have le := covers (routeSide i j σ) σ rfl h t al
    rw [one_mul] at le
    rw [levelRank_copies,one_mul,eq]
    exact Nat.pow_le_pow_left le N
  · apply pinned_exclusion hN j w (routeCut i j) (routeCut_face i j ne)
    intro b
    rw [eq,one,one_pow]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
