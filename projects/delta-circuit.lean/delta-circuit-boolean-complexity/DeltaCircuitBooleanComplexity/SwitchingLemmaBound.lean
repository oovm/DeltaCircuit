import DeltaCircuitBooleanComplexity.SwitchingLemmaCode

namespace DeltaCircuit.BooleanComplexity

variable {n w d ℓ : Nat}

instance decidableBad (ρ : RandomRestriction n) (dnf : Dnf n) (d : Nat) :
    Decidable (dnf.IsBad ρ d) := by
  unfold Dnf.IsBad
  infer_instance

abbrev BadFamily (dnf : Dnf n) (ℓ d : Nat) :=
  { ρ : CanonicalFamily n ℓ // dnf.IsBad ρ.val d }

abbrev AdviceWord (w d : Nat) := Fin d → Fin w × Bool × Bool

def unpackAdvice (n : Nat) (word : AdviceWord w d) : List (SwitchingAdvice n) :=
  List.ofFn fun i => ⟨(word i).1.val, (word i).2.1, (word i).2.2⟩

theorem pack_advice (a : List (SwitchingAdvice n)) (len : a.length = d)
    (bounded : ∀ u ∈ a, u.position < w) :
    ∃ word : AdviceWord w d, unpackAdvice n word = a := by
  subst d
  refine ⟨fun i => (⟨(a.get i).position, bounded _ (List.get_mem _ _)⟩,
    (a.get i).value, (a.get i).last), ?_⟩
  exact List.ofFn_get a

/-- Selecting any decodable witness suffices: its left inverse forces injectivity. -/
theorem bad_family_embedding (dnf : Dnf n) (width : ∀ t ∈ dnf, t.length ≤ w)
    (nodup : dnf.TermsNodup) (ℓ d : Nat) :
    Nonempty (BadFamily dnf ℓ d ↪ CanonicalFamily n (ℓ - d) × AdviceWord w d) := by
  let readCode := fun code : CanonicalFamily n (ℓ - d) × AdviceWord w d =>
    (decode dnf code.1.val (unpackAdvice n code.2)).map RandomRestriction.canonical
  have codes : ∀ ρ : BadFamily dnf ℓ d, ∃ c, readCode c = some ρ.val.val := by
    intro ρ
    obtain ⟨τ, a, len, bounded, recovers⟩ := exists_bad_code dnf width nodup ρ.val ρ.property
    obtain ⟨word, eq⟩ := pack_advice a len bounded
    refine ⟨(τ, word), ?_⟩
    dsimp only [readCode]
    rw [eq]
    exact recovers
  choose code recovered using codes
  refine ⟨⟨code, ?_⟩⟩
  intro ρ σ same
  apply Subtype.ext
  apply Subtype.ext
  exact Option.some.inj ((recovered ρ).symm.trans ((congrArg readCode same).trans (recovered σ)))

/-- Fixed-size restriction form of the switching count, before division by the sample size. -/
theorem bad_family_card_le (dnf : Dnf n) (width : ∀ t ∈ dnf, t.length ≤ w)
    (nodup : dnf.TermsNodup) (ℓ d : Nat) :
    Fintype.card (BadFamily dnf ℓ d) ≤
      Nat.choose n (ℓ - d) * 2 ^ (n - (ℓ - d)) * (4 * w) ^ d := by
  obtain ⟨e⟩ := bad_family_embedding dnf width nodup ℓ d
  have h := Fintype.card_le_of_injective e e.injective
  unfold AdviceWord at h
  rwa [Fintype.card_prod, RandomRestriction.card_canonicalFamily, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, show w * (2 * 2) = 4 * w by omega] at h

end DeltaCircuit.BooleanComplexity
