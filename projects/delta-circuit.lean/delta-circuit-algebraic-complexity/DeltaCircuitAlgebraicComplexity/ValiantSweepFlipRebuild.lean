import DeltaCircuitAlgebraicComplexity.ValiantSweepFlipFamily

/-! Each summand chooses its own direction and its own completion.
Recover the same target by dropping one switch on both frozen sides. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] {d n : ℕ} {c : Side} {es : List Side}
  {f : Ports Q d → K} {g : J → Ports Q d → K} {φ : Ports Q d → Ports Q d}

def flipBudget (n : ℕ) : ℕ → ℕ
  | 0 => n
  | r+1 => probeBudget (flipBudget n r)

theorem flip_rebuild (a : Q) (S : Finset J)
    (one : ∀ e ∈ es, Separated (cutTable e f) 1)
    (same : ∀ z, Off z → subtotal g S z = f z)
    (keep : KeepsJoins φ) (cheap : ∀ k ∈ S, SomeReading c es n (g k ∘ φ)) :
    FillsAt c (flipBudget (S.card * n) es.length) φ f := by
  induction es generalizing φ with
  | nil =>
    have low (k) (hk : k ∈ S) : Readable c n (g k ∘ φ) := by
      obtain ⟨v,hv,rep⟩ := cheap k hk
      have eq : v = c := hv
      exact eq ▸ rep
    exact ⟨_,read_batch (f := fun k => g k ∘ φ) S low,fun z hz => same (φ z) hz⟩
  | cons e es ih =>
    have tail (u) (hu : u ∈ es) := one u (List.mem_cons_of_mem _ hu)
    apply fill_from_freezes a keep (one e (List.mem_cons_self ..))
    · intro b
      apply ih tail (keep_freeze keep e b).1
      exact fun k hk => (freeze_family (cheap k hk) b).1
    · intro b
      apply ih tail (keep_freeze keep e b).2
      exact fun k hk => (freeze_family (cheap k hk) b).2

theorem flip_resists (a : Q) (S : Finset J)
    (one : ∀ e ∈ es, Separated (cutTable e f) 1)
    (same : ∀ z, Off z → subtotal g S z = f z)
    (hard : Unfillable f c (flipBudget (S.card * n) es.length)) :
    ∃ k ∈ S, ∀ v, FlipFamily c es v → Unfillable (g k) v n := by
  by_contra no
  have pick (k) (hk : k ∈ S) :
      ∃ h, SomeReading c es n h ∧ ∀ z, Off z → h z = g k z := by
    have miss : ¬ ∀ v, FlipFamily c es v → Unfillable (g k) v n := fun h => no ⟨k,hk,h⟩
    unfold Unfillable Expensive at miss
    push Not at miss
    obtain ⟨v,hv,h,agree,r,rep,le⟩ := miss
    exact ⟨h,⟨v,hv,r,le,rep⟩,agree⟩
  choose! H cost agree using pick
  have eq (z) (hz : Off z) : subtotal H S z = f z :=
    (sum_congr rfl fun k hk => agree k hk z hz).trans (same z hz)
  obtain ⟨u,⟨r,le,rep⟩,ok⟩ := flip_rebuild (φ := id) a S one eq
    (fun _ _ _ => rfl) cost
  exact le.not_gt (hard u ok r rep)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
