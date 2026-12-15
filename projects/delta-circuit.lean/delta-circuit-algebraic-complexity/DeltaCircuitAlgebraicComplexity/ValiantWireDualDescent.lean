import DeltaCircuitAlgebraicComplexity.ValiantWireDualProbe

/-! A scheduled low rank persists under every further legal probe.
Failure of all choices would give a single decomposition contradicting
the common layer bound on the final alphabet. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset
open scoped Classical

variable {E K I J D : Type} [Field K] [Fintype I] [Fintype J] [Fintype D]
  {v w L : ℕ}

/-- The successive probes may depend on all previously chosen probes. -/
theorem descend (bad : I → ∀ n, Probe E K n w → Prop)
    (down : ∀ i n m (e : Probe E K n w) (g : Probe E K m n),
      bad i n e → bad i m (.seq e g))
    (find : ∀ i k, k < Fintype.card I → ∀ e : Probe E K (v * L ^ (k+1)) w,
      ∃ g : Probe E K (v * L ^ k) (v * L ^ (k+1)), bad i _ (.seq e g))
    (s : Finset I) (k : ℕ) (cap : k + s.card ≤ Fintype.card I)
    (e : Probe E K (v * L ^ (k + s.card)) w) :
    ∃ f : Probe E K (v * L ^ k) w, ∀ i ∈ s, bad i _ f := by
  induction s using Finset.induction_on generalizing k with
  | empty => exact ⟨e,by simp⟩
  | @insert i s fresh ih =>
    rw [card_insert_of_notMem fresh] at cap e
    rw [show k + (s.card + 1) = k+1+s.card by omega] at e
    obtain ⟨h,old⟩ := ih (k+1) (by omega) e
    obtain ⟨g,new⟩ := find i k (by omega) h
    refine ⟨.seq h g,fun y hy => ?_⟩
    rcases mem_insert.mp hy with rfl|mem
    · exact new
    · exact down y _ _ h g (old y mem)

theorem persistent (bad : I → ∀ n, Probe E K n w → Prop)
    (down : ∀ i n m (e : Probe E K n w) (g : Probe E K m n),
      bad i n e → bad i m (.seq e g))
    (exclude : ∀ e : Probe E K v w, ¬ ∀ i, bad i v e)
    (room : v * L ^ Fintype.card I ≤ w) :
    ∃ i k, k < Fintype.card I ∧ ∃ e : Probe E K (v * L ^ (k+1)) w,
      ∀ g : Probe E K (v * L ^ k) (v * L ^ (k+1)), ¬ bad i _ (.seq e g) := by
  by_contra! failure
  have size : v * L ^ (0 + (univ : Finset I).card) ≤ w := by simpa using room
  obtain ⟨f,h⟩ := descend bad down failure univ 0 (by simp) (.box fun _ => Fin.castLEEmb size)
  have finish (n : ℕ) (eq : n = v) (g : Probe E K n w)
      (all : ∀ i ∈ (univ : Finset I), bad i n g) : False := by
    subst n
    exact exclude g (fun i => all i (mem_univ _))
  exact finish _ (by simp) f h

/-- The selected subtotal is one of the original summands. Its allowance
is fixed before either the common outer probe or the adversarial inner one. -/
theorem robust (time : J → ℕ) (F : I → Ends (J × D) (Fin w) → K)
    (eq : ∀ z, agree K z = ∑ i, F i z) (budget : I → ℕ)
    (pos : 0 < v) (small : ∑ i, budget i < v ^ Fintype.card D)
    (room : v * L ^ Fintype.card I ≤ w) :
    ∃ i k, k < Fintype.card I ∧ ∃ e : Probe (J × D) K (v * L ^ (k+1)) w,
      ∀ g : Probe (J × D) K (v * L ^ k) (v * L ^ (k+1)),
        ∀ a j s B, ReadAt time a j s B → budget i < cutRank a (g.run (e.run (F i))) := by
  let bad (i : I) (n : ℕ) (e : Probe (J × D) K n w) : Prop :=
    ∃ a j s B, ReadAt time a j s B ∧ cutRank a (e.run (F i)) ≤ budget i
  have down (i : I) (n m : ℕ) (e : Probe (J × D) K n w) (g : Probe (J × D) K m n)
      (h : bad i n e) : bad i m (.seq e g) := by
    obtain ⟨a,j,s,B,read,le⟩ := h
    exact ⟨a,j,s,B,read,(g.rank a (e.run (F i))).trans le⟩
  have exclude (e : Probe (J × D) K v w) : ¬ ∀ i, bad i v e := by
    intro all
    obtain ⟨i,high⟩ := common_subtotal time (fun i => e.run (F i)) (e.exact_sum F eq)
      pos budget small
    obtain ⟨a,j,s,B,read,le⟩ := all i
    exact (not_lt_of_ge le) (high a j s B read)
  obtain ⟨i,k,hk,e,good⟩ := persistent bad down exclude room
  refine ⟨i,k,hk,e,fun g a j s B read => ?_⟩
  exact lt_of_not_ge fun le => good g ⟨a,j,s,B,read,le⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
