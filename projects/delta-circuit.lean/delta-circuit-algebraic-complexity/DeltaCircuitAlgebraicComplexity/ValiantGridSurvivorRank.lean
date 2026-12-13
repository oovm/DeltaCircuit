import DeltaCircuitAlgebraicComplexity.ValiantGridWordSum

/-! Each remaining word contributes its full dimension. All surviving
terms may choose their cuts independently after the cancellations. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {d N : ℕ} {A I K : Type} [Field K] [Fintype A] [Fintype I]
  {s : Finset (Fin d)} {t : Finset I} {z : I → Format (Arena d) K}

def wordRead (s : Finset (Fin d)) (σ : Fin d → Bool) (b : A) (x y : s → A) : Arena d → A
  | .inl _ => b
  | .inr (e,p) => if h : e ∈ s then if p = σ e then x ⟨e,h⟩ else y ⟨e,h⟩ else b

theorem word_identity (K : Type) [Field K] (s : Finset (Fin d)) (σ : Fin d → Bool)
    (b : A) : (sampled (wordRead s σ b) (wordTarget K A s)).rank = (Fintype.card A)^s.card := by
  classical
  have eq : sampled (wordRead s σ b) (wordTarget K A s) = (1 : Matrix (s → A) (s → A) K) := by
    ext x y
    have ok : (∀ e ∈ s, wordRead s σ b x y (tipAt e true) =
        wordRead s σ b x y (tipAt e false)) ↔ x = y := by
      constructor
      · intro good
        funext ⟨e,h⟩
        cases p : σ e <;> simpa [wordRead,tipAt,p,h,eq_comm] using good e h
      · rintro rfl e h
        simp [wordRead,tipAt,h]
    simp only [sampled,of_apply,wordTarget,ok]
    exact Matrix.one_apply.symm
  rw [eq,rank_one,Fintype.card_fun,Fintype.card_coe]

omit [Fintype I] in
theorem WordSum.ranks [Nonempty A] (src : WordSum A z s t)
    (σ : Fin d → Bool) (g : I → Arena d → ℝ) (u : I → ℝ)
    (ok : ∀ a ∈ t, exposes s σ (g a) (u a)) :
    (Fintype.card A)^s.card ≤ ∑ a ∈ t, levelRank (g a) (u a) (z a) := by
  classical
  obtain ⟨f,sum,loc⟩ := src
  let b := Classical.arbitrary A
  let w := wordRead s σ b
  have le := sample_rank_total w f t
  rw [sum,word_identity] at le
  refine le.trans (Finset.sum_le_sum fun a ha => ?_)
  apply read_rank (y := box (f a)) (f := f a) (loc a) (g a) (u a) w
  · rintro x y y' (v | ⟨e,p⟩) hs
    · rfl
    by_cases mem : e ∈ s
    · have hp : p = σ e := by
        by_contra ne
        have eq : p = !(σ e) := by cases p <;> cases h : σ e <;> simp_all
        exact (ok a ha e mem).2 (by rw [← eq]; exact hs)
      simp [w,wordRead,mem,hp]; rfl
    · simp [w,wordRead,mem]; rfl
  · rintro x x' y (v | ⟨e,p⟩) hs
    · rfl
    by_cases mem : e ∈ s
    · have hp : p ≠ σ e := by
        rintro rfl
        exact hs (ok a ha e mem).1
      simp [w,wordRead,mem,hp]; rfl
    · simp [w,wordRead,mem]; rfl

theorem FromFamily.survivor_rank [DecidableEq I]
    (src : FromFamily (copies (fullBlock d K) N) z)
    (groups : Fin d → Finset I) (s : Finset (Fin d))
    (low : ∀ i ∈ s, (∑ a ∈ groups i, levelRank (isolateTip i) 1 (z a)) < 2^N)
    (σ : Fin d → Bool) (g : I → Arena d → ℝ) (u : I → ℝ)
    (ok : ∀ a ∈ survivors groups s, exposes sᶜ σ (g a) (u a)) :
    2^(N*sᶜ.card) ≤ ∑ a ∈ survivors groups s, levelRank (g a) (u a) (z a) := by
  obtain ⟨Q,fq,card,sum⟩ := src.erase_many groups s low
  have pos : 0 < Fintype.card Q := by rw [card]; positivity
  let := Fintype.card_pos_iff.mp pos
  rw [pow_mul,← card]
  exact sum.ranks σ g u ok

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
