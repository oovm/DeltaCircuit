import DeltaCircuitAlgebraicComplexity.ValiantAmplifyRecovery

/-! Uniform decoding costs for formulas, branching programs, and circuits. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
open MvPolynomial Finset
open scoped Classical

variable {σ I A K : Type} [Field K]

/-- Only the two closure properties used by the decoder and budget monotonicity. -/
structure Stable (M : Measure K) : Prop where
  weaken : ∀ {σ : Type} {p : MvPolynomial σ K} {s t}, M p s → s ≤ t → M p t
  project : ∀ {σ τ : Type} {p : MvPolynomial σ K} {s} {f : σ → MvPolynomial τ K},
    M p s → Simple f → M (bind₁ f p) s
  sub : ∀ {σ : Type} {p q : MvPolynomial σ K} {s t}, M p s → M q t → M (p-q) (s+t+1)

theorem stable_tree (K : Type) [Field K] : Stable (K := K) Formula where
  weaken := by
    rintro _ _ _ _ ⟨_,tr,h⟩ le
    exact ⟨_,tr,h.trans le⟩
  project := by
    rintro _ _ _ _ _ ⟨_,tr,h⟩ simple
    exact ⟨_,tr.project simple,h⟩
  sub := by
    rintro _ _ _ _ _ ⟨_,t,h⟩ ⟨_,u,g⟩
    exact ⟨_,t.sub u,by omega⟩

theorem stable_program (K : Type) [Field K] (m : Mode) : Stable (K := K) (Computes m) where
  weaken h le := h.weaken le
  project h simple := h.project simple
  sub := by
    rintro _ _ _ _ _ ⟨_,_,a,h,ca⟩ ⟨_,_,b,k,cb⟩
    exact ⟨_,_,(append_run a b).extend (.sub (.inr h) (.inl k)),Set.mem_insert ..,by omega⟩

variable {M : Measure K} [DecidableEq I] {q : MvPolynomial (Input σ I A) K} {s : ℕ}

theorem Stable.cost (h : Stable M) (l : List I) (small : M q s) :
    M (keep l q) (2^l.length*(s+1)-1) := by
  induction l with
  | nil => simpa [keep] using small
  | cons i l ih =>
    rw [keep,List.length_cons,pow_succ',mul_assoc]
    have pos : 0 < 2^l.length*(s+1) := by positivity
    exact h.weaken (h.sub ih (h.project ih (simple_drop i))) (by omega)

variable [DecidableEq A] [Fintype I] [Fintype A]

theorem Stable.decode (h : Stable M) {p : MvPolynomial σ K} (small : M q s)
    (few : (filtered (q - tag I A p)).support.card < Fintype.card A ^ Fintype.card I) :
    M p (2^Fintype.card I*(s+1)) := by
  obtain ⟨z,hz⟩ := recover p q few
  have run := h.cost (univ : Finset I).toList small
  rw [length_toList,card_univ] at run
  rw [← hz]
  exact h.weaken (h.project run (simple_select z)) (Nat.sub_le ..)

theorem Stable.direct (h : Stable M) {p : MvPolynomial σ K} (small : M q s)
    (del : ∀ i, dropGroup i q = 0)
    (few : (q - tag I A p).support.card < Fintype.card A ^ Fintype.card I) : M p s := by
  obtain ⟨z,hz⟩ := recover_plain p q del few
  rw [← hz]
  exact h.project small (simple_select z)

end DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
