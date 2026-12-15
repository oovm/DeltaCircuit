import DeltaCircuitAlgebraicComplexity.ValiantSpecializeStep

/-! One common pool suffices for every requested output, without recomputing shared gates. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

open Filter

variable {F : ℕ → Type} [∀ i, Field (F i)] {K σ : Type} [Field K] [Finite σ]
  {φ : (∀ i, F i) →+* K} {m : Mode} {n : ℕ}

/-- One limiting program serves *all* output sequences drawn from its pools.
This keeps common subexpressions shared even when outputs vary with the field. -/
theorem track_stock (a : Agrees φ) {S : ∀ i, Pool σ (F i)}
    (h : ∀ᶠ i in large, Stock m (S i) n) :
    ∃ T : Pool σ K, Stock m T n ∧ ∀ q : ∀ i, MvPolynomial σ (F i),
      (∀ᶠ i in large, q i ∈ S i) → ∃ p ∈ T, Tracks φ p q := by
  induction n generalizing S with
  | zero =>
    refine ⟨_,.initial,fun q hq => track_atom φ ?_⟩
    exact (h.and hq).mono fun i hi => by
      have e := hi.2
      rw [zero_stock hi.1 rfl] at e
      exact e
  | succ n ih =>
    obtain ⟨o,ho⟩ := Ultrafilter.eventually_exists_iff.mp
      (h.mono fun _ hi => peel hi (Nat.succ_ne_zero _))
    obtain ⟨z,hz⟩ := pick ho
    obtain ⟨T,run,read⟩ := ih (S := fun i => (z i).1) (hz.mono fun _ e => e.1)
    obtain ⟨p,hp,tp⟩ := read (fun i => (z i).2.1) (hz.mono fun _ e => e.2.1)
    obtain ⟨r,hr,tr⟩ := read (fun i => (z i).2.2) (hz.mono fun _ e => e.2.2.1)
    have step := lift_gate a o (m := m) hp hr tr (hz.mono fun _ e => e.2.2.2.1)
    refine ⟨_,.extend run step,fun q hq => ?_⟩
    have cases' : ∀ᶠ i in large,
        q i = o.eval (z i).2.1 (z i).2.2 ∨ q i ∈ (z i).1 := by
      exact (hz.and hq).mono fun i hi => by
        have e := hi.2
        rw [hi.1.2.2.2.2] at e
        exact e
    rcases Ultrafilter.eventually_or.mp cases' with new | old
    · exact ⟨_,Set.mem_insert _ _,tp.join tr o new⟩
    obtain ⟨w,hw,tw⟩ := read q old
    exact ⟨w,Set.mem_insert_of_mem _ hw,tw⟩

theorem track_program (a : Agrees φ) {q : ∀ i, MvPolynomial σ (F i)}
    (h : ∀ᶠ i in large, Computes m (q i) n) :
    ∃ p, Computes m p n ∧ Tracks φ p q := by
  have pickRun : ∀ᶠ i in large, ∃ k : Fin (n+1), ∃ S : Pool σ (F i),
      Stock m S k.val ∧ q i ∈ S := by
    refine h.mono fun i hi => ?_
    obtain ⟨S,k,r,out,le⟩ := hi
    exact ⟨⟨k,Nat.lt_succ_of_le le⟩,S,r,out⟩
  obtain ⟨k,hk⟩ := Ultrafilter.eventually_exists_iff.mp pickRun
  obtain ⟨S,hS⟩ := pick hk
  obtain ⟨T,run,read⟩ := track_stock a (S := S) (m := m) (n := k.val) (hS.mono fun _ e => e.1)
  obtain ⟨p,hp,tp⟩ := read q (hS.mono fun _ e => e.2)
  exact ⟨p,⟨T,_,run,hp,Nat.le_of_lt_succ k.isLt⟩,tp⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
