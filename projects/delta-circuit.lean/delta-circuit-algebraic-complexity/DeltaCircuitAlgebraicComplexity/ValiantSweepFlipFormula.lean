import DeltaCircuitAlgebraicComplexity.ValiantSweepFlipPartner

/-! The list of switches is chosen after the original formula, source,
cut and first partner. One further atom works on the entire XOR family. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {K Q : Type} [Field K] [Fintype Q] {d m h t p r : ℕ}

def FlipSource (f : Atom d t → Ports Q d → K) (m h p r : ℕ) : Prop :=
  let w := Fintype.card Q
  ∃ i, ∀ c, Fits i c → c 0 = true → m ≤ (boundary c d).card →
    ∃ j, i ≠ j ∧ Unfillable (f i * f j) c (w ^ flipExponent (p+h) r) ∧
      ∀ es : List Side, es.length ≤ r → (∀ e ∈ es, Fits j e) →
        ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ v, FlipFamily c es v →
          Unfillable (f k) v (w^h) ∧ ∀ u, Fits k u → h < transfer d v u

theorem flip_source {f : Atom d t → Ports Q d → K} (a : Q) (pure : Pure f)
    (quiet : ∀ z, Off z → ∑ k, f k z = 0) (wide : 9 ≤ Fintype.card Q)
    (few : Fintype.card (Atom d t) ≤ Fintype.card Q ^ p)
    (source : UnfillableSource f m (Fintype.card Q ^ flipExponent (p+h) r)) :
    FlipSource f m h p r := by
  obtain ⟨i,hi⟩ := source
  refine ⟨i,fun c fits root large => ?_⟩
  obtain ⟨j,ij,hard⟩ := hi c fits root large
  refine ⟨j,ij,hard,fun es size allowed => ?_⟩
  have first := forget_source (pure i c fits) hard
  have gap := flip_scale wide few h size
  obtain ⟨k,kj,all⟩ := flip_partner (n := Fintype.card Q ^ h) (es := es) a quiet
    (fun e he => pure j e (allowed e he)) (fun u ok b cost => gap.trans_lt (first u ok b cost))
  have pos : 0 < Fintype.card Q := by omega
  have far (v) (hv : FlipFamily c es v) (u) (hu : Fits k u) : h < transfer d v u :=
    lt_of_not_ge fun le => ((unfillable_both (all v hv)).1 _ (move_one a v (pure k u hu))).not_ge
      (Nat.pow_le_pow_right pos le)
  have ki : k ≠ i := by
    rintro rfl
    exact (Nat.one_le_pow h _ pos).not_gt
      ((unfillable_both (all c (flip_base c es))).1 1 (pure _ c fits))
  exact ⟨k,ki,kj,fun v hv => ⟨all v hv,far v hv⟩⟩

def FlipTable (K : Type) [Field K] (d m h p r t : ℕ) (a b : Q) : Prop :=
  (∃ c, WideAt d m t c) ∧
  ∃ f : Atom d t → Ports Q d → K, Pure f ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, f i z) ∧
    FlipSource f m h p r

theorem collapse_flip_table (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ r h d W : ℕ, let p := 8*k+1; let m := p*3+(flipExponent (p+h) r*12+1)+1
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ allowance d t < w^p ∧
          ∀ a b : Fin w, FlipTable K d m h p r t a b := by
  obtain ⟨k,all⟩ := collapse_unfillable small
  refine ⟨k,fun r h d W hd long => ?_⟩
  obtain ⟨w,t,wide,few,tab⟩ := all (flipExponent (8*k+1+h) r) d (W+8) hd long
  refine ⟨w,t,by omega,few,fun a b => ?_⟩
  obtain ⟨cuts,f,pure,eq,source⟩ := tab a b
  refine ⟨cuts,f,pure,eq,flip_source a pure ?_ ?_ ?_ source⟩
  · intro z bad
    rw [← eq,diagonal_input,ite_eq_right bad]
  · rw [Fintype.card_fin]; omega
  · rw [Fintype.card_fin]; exact ((atom_count d t).trans_lt few).le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
