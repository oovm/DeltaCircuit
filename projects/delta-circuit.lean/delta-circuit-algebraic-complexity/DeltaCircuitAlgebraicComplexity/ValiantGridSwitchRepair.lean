import DeltaCircuitAlgebraicComplexity.ValiantGridExchangeProduct

/-! Only expensive switches need to prescribe an orientation. The test
that hides cheap faces is used for alignment, never to bound the actual rank. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open scoped Classical
variable {d : ℕ} {K : Type} [Field K] {c p : ℝ} {z : Format (Arena d) K}
  {σ : Fin d → Bool} {h : Arena d → ℝ} {t M : ℝ}

def screen (z : Format (Arena d) K) (h : Arena d → ℝ) (t M : ℝ) : Arena d → ℝ
  | .inl a => h (.inl a)
  | .inr (e,b) => if M < switchFactor z h t e then h (tipAt e b) else t

theorem screen_face (e : Fin d) (b : Bool) :
    Faces (screen z h t M) t e b ↔ Faces h t e b ∧ M < switchFactor z h t e := by
  by_cases a : M < switchFactor z h t e <;> simp [Faces,screen,tipAt,a]

theorem align_screen (ok : Aligned σ (screen z h t M) t) :
    ∃ s : Finset (Fin d), Aligned σ (exchange h s) t ∧
      ∀ e ∈ s, switchFactor z h t e ≤ M := by
  let s := Finset.univ.filter fun e => Faces h t e (!(σ e))
  have mem (e : Fin d) : e ∈ s ↔ Faces h t e (!(σ e)) := by simp [s]
  refine ⟨s,?_,?_⟩
  · intro e
    by_cases he : e ∈ s
    · have left := ((mem e).mp he).1
      simp [exchange,tipAt,he] at left ⊢
      exact fun _ => left
    · intro l
      have f := mt (mem e).mpr he
      simp only [Faces,Bool.not_not,not_and,not_not] at f
      simpa [exchange,tipAt,he] using f (by simpa [exchange,tipAt,he] using l)
  · intro e he
    apply le_of_not_gt
    intro big
    have eq := ok.face ((screen_face e (!(σ e))).mpr ⟨(mem e).mp he,big⟩)
    cases q : σ e <;> simp [q] at eq

theorem compatible_screen (ok : Compatible σ (screen z h t M) t) :
    ∃ s : Finset (Fin d), Compatible σ (exchange h s) t ∧
      ∀ e ∈ s, switchFactor z h t e ≤ M := by
  rcases ok with a | a
  · obtain ⟨s,u,v⟩ := align_screen a
    exact ⟨s,Or.inl u,v⟩
  · obtain ⟨s,u,v⟩ := align_screen a
    exact ⟨s,Or.inr u,v⟩

theorem Stock.repair (a : Stock d K c z p) (m : 1 ≤ M)
    (ok : Compatible σ (screen z h t M) t) :
    ∃ s : Finset (Fin d), Compatible σ (exchange h s) t ∧
      (levelRank (exchange h s) t z : ℝ) ≤ levelRank h t z * M^d := by
  obtain ⟨s,al,le⟩ := compatible_screen ok
  refine ⟨s,al,?_⟩
  rw [a.exchange_product]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∏ _e ∈ s, M := Finset.prod_le_prod₀ (fun i _ => by unfold switchFactor; positivity) le
    _ = M^s.card := Finset.prod_const _
    _ ≤ M^d := pow_le_pow_right₀ m (by simpa using s.card_le_univ)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
