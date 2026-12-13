import DeltaCircuitAlgebraicComplexity.ValiantGridCrossBlock

/-! Two fixed stocks can cover every orientation at an exponential
discount. This refutes the rank-only relaxation, not the decoder identity. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K] {c p : ℝ} {z : Format (Arena d) K}

theorem Stock.profile_power (s : Stock d K c z p) (N : ℕ) :
    ∃ w, Stock d K c w (p^N) ∧ ∀ h t, levelRank h t w = levelRank h t z ^ N := by
  induction N with
  | zero =>
    rw [pow_zero]
    refine ⟨_,.empty,fun h t => ?_⟩
    rw [pow_zero]
    exact Cut.unit_value _ K
  | succ N ih =>
    obtain ⟨w,a,eq⟩ := ih
    obtain ⟨v,b,m⟩ := a.concat_profile s
    rw [pow_succ]
    exact ⟨v,b,fun h t => by rw [m,eq,pow_succ]⟩

def TwoProfiles (c : ℝ) (y : Format (Arena d) K) (B : ℝ) : Prop :=
  ∃ w : Bool → Format (Arena d) K, (∀ b, ∃ q, Stock d K c (w b) q ∧ q ≤ B) ∧
    ∀ σ, ∃ b, Handles σ (w b) y 1

theorem two_profiles_discount (K : Type) [Field K] (hc : 0 < c) (hd : 3 ≤ d) :
    ∃ r : ℝ, 0 < r ∧ r < Real.exp (2/c)^d ∧
      ∀ N : ℕ, TwoProfiles c (copies (fullBlock d K) N) (r^N) := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have ne : i ≠ j := by intro e; have a := congrArg Fin.val e; simp [i,j] at a
  choose u q stock price _one covers using cheap_cross_block K hc hd i j ne
  refine ⟨max (q false) (q true),(stock false).pos.trans_le (le_max_left _ _),
    max_lt (price false) (price true),?_⟩
  intro N
  choose w buy eq using fun b => (stock b).profile_power N
  refine ⟨w,fun b => ⟨_,buy b,?_⟩,?_⟩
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

theorem orientation_barrier (K : Type) [Field K] (hc : 0 < c) (hd : 3 ≤ d)
    (D : ℝ) (hD : 0 < D) :
    ∃ (N : ℕ) (B : ℝ), 0 < B ∧ TwoProfiles c (copies (fullBlock d K) N) B ∧
      D * (2 * B) < (Real.exp (2/c)^d)^N := by
  obtain ⟨r,pos,lt,a⟩ := two_profiles_discount K hc hd
  obtain ⟨N,small⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (D*2) by positivity)
    ((div_lt_one (by positivity : 0 < Real.exp (2/c)^d)).mpr lt)
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at small
  refine ⟨N,r^N,by positivity,a N,?_⟩
  rwa [← mul_assoc,mul_comm (D*2)]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
