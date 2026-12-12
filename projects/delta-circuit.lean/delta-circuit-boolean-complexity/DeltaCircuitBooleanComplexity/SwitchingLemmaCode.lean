import DeltaCircuitBooleanComplexity.SwitchingLemmaInjection
import DeltaCircuitBooleanComplexity.SwitchingLemmaCanonical

namespace DeltaCircuit.BooleanComplexity

variable {n w d ℓ : Nat}

theorem RandomRestriction.IsCanonical.image {ρ : RandomRestriction n}
    (h : ρ.IsCanonical) (path : List (Fin n × Bool)) (γ : Fin n → Bool) :
    (ρ.image path γ).IsCanonical := by
  intro i hi
  obtain ⟨mem, outside⟩ := Finset.mem_sdiff.mp hi
  simp only [RandomRestriction.image, if_neg outside, h i mem]

theorem RandomRestriction.canonical_recover {ρ τ : RandomRestriction n}
    (h : ρ.IsCanonical) (free : τ.free = ρ.free)
    (fixed : ∀ i, i ∉ ρ.free → τ.fixedValue i = ρ.fixedValue i) :
    τ.canonical = ρ := by
  have eq : τ.canonical = ρ.canonical := by
    unfold canonical
    rw [free]
    congr 1
    funext i
    by_cases hi : i ∈ ρ.free
    · simp [hi]
    · simp [hi, fixed i hi]
  exact eq.trans (canonical_of_canonical h)

/-- The position field refers to the original term, even when restrictions shorten it. -/
private theorem chunk_positions (free : List (Literal n × Nat))
    (entries : List (Fin n × Bool)) (γ : Fin n → Bool)
    (bound : ∀ e ∈ free, e.2 < w) :
    ∀ a ∈ (encodeChunk free entries γ).1, a.position < w := by
  induction free generalizing entries γ with
  | nil => simp [encodeChunk]
  | cons head tail ih =>
    cases entries with
    | nil => simp [encodeChunk]
    | cons entry rest =>
      rw [encodeChunk_cons]
      intro a ha
      rcases List.mem_cons.mp ha with rfl | mem
      · exact bound head (by simp)
      · exact ih rest (Function.update γ head.1.index head.1.value)
          (fun e he => bound e (List.mem_cons_of_mem _ he)) a mem

theorem encode_positions (dnf : Dnf n) (width : ∀ t ∈ dnf, t.length ≤ w)
    (fuel : Nat) (σ : Fin n → Option Bool) (γ : Fin n → Bool)
    (path : List (Fin n × Bool)) :
    ∀ a ∈ (encodeFromAux fuel dnf σ γ path).1, a.position < w := by
  induction fuel generalizing σ γ path with
  | zero => simp [encodeFromAux]
  | succ fuel ih =>
    cases path with
    | nil => simp [encodeFromAux]
    | cons entry rest =>
      rw [encodeFromAux.eq_3]
      cases live : Dnf.firstLive σ dnf with
      | none => simp
      | some t =>
        have bound : ∀ e ∈ Term.freeWithPositions σ t, e.2 < w := by
          rintro ⟨lit, pos⟩ he
          exact lt_of_lt_of_le (Term.freeWithPositions_position_lt σ t he)
            (width t (Dnf.firstLive_mem live))
        dsimp only
        split
        · simp
        · intro a ha
          rcases List.mem_append.mp ha with left | right
          · exact chunk_positions _ _ _ bound a left
          · exact ih _ _ _ a right

/-- The decoder recovers the entire canonical representative, including its unused bits. -/
theorem exists_bad_code (dnf : Dnf n) (width : ∀ t ∈ dnf, t.length ≤ w)
    (nodup : dnf.TermsNodup) (ρ : CanonicalFamily n ℓ) (bad : dnf.IsBad ρ.val d) :
    ∃ (τ : CanonicalFamily n (ℓ - d)) (a : List (SwitchingAdvice n)),
      a.length = d ∧ (∀ u ∈ a, u.position < w) ∧
      (decode dnf τ.val a).map RandomRestriction.canonical = some ρ.val := by
  obtain ⟨path, a, γ, consumed, decoded, len, free, distinct, alen, enc, dec, hf, hv⟩ :=
    decode_encode_bad dnf ρ.val d nodup bad
  have size : (ρ.val.image path γ).free.card = ℓ - d := by
    have cnt := RandomRestriction.freeCount_image ρ.val path γ free distinct
    change (ρ.val.image path γ).free.card = ρ.val.free.card - path.length at cnt
    rw [cnt, ρ.property.2, len]
  refine ⟨⟨ρ.val.image path γ, ρ.property.1.image path γ, size⟩, a, alen, ?_, ?_⟩
  · have h := encode_positions dnf width path.length ρ.val.asFunction (fun _ => false) path
    unfold encodeFrom at enc
    rw [enc] at h
    exact h
  · change (decode dnf (ρ.val.image path γ) a).map RandomRestriction.canonical = _
    rw [dec, Option.map_some, RandomRestriction.canonical_recover ρ.property.1 hf hv]

end DeltaCircuit.BooleanComplexity
