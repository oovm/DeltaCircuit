import DeltaCircuitAlgebraicComplexity.ValiantWireAlphabetBox

/-! Choose one original subtotal before *both* the next subalphabet
and the scheduled read. The number of losses depends on cut types only. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Box
open Finset
open scoped Classical

variable {E K I J D : Type} [Field K] [Fintype E] [Fintype I] [Fintype J] [Fintype D]
  {v w L : ℕ}

omit [Fintype E] in
/-- Failure for one index is hereditary. A further restriction retains
all failures already found, including their individual witnessing cuts. -/
theorem descend (bad : I → ∀ n, Map E n w → Prop)
    (down : ∀ i n m (e : Map E n w) (g : Map E m n),
      bad i n e → bad i m (fun j => (g j).trans (e j)))
    (find : ∀ i k, k < Fintype.card I → ∀ e : Map E (v * L ^ (k+1)) w,
      ∃ g : Map E (v * L ^ k) (v * L ^ (k+1)), bad i _ (fun j => (g j).trans (e j)))
    (s : Finset I) (k : ℕ) (cap : k + s.card ≤ Fintype.card I)
    (e : Map E (v * L ^ (k + s.card)) w) :
    ∃ f : Map E (v * L ^ k) w, ∀ i ∈ s, bad i _ f := by
  induction s using Finset.induction_on generalizing k with
  | empty => exact ⟨e,by simp⟩
  | @insert i s fresh ih =>
    rw [card_insert_of_notMem fresh] at cap e
    rw [show k + (s.card + 1) = k+1+s.card by omega] at e
    obtain ⟨h,old⟩ := ih (k+1) (by omega) e
    obtain ⟨g,new⟩ := find i k (by omega) h
    refine ⟨fun j => (g j).trans (h j),fun y hy => ?_⟩
    rcases mem_insert.mp hy with rfl|mem
    · exact new
    · exact down y _ _ h g (old y mem)

omit [Fintype E] in
/-- One of at most |I| candidate scales works. The outer box and the
subtotal are fixed before the adversary chooses the next box or a cut. -/
theorem persistent (bad : I → ∀ n, Map E n w → Prop)
    (down : ∀ i n m (e : Map E n w) (g : Map E m n),
      bad i n e → bad i m (fun j => (g j).trans (e j)))
    (exclude : ∀ e : Map E v w, ¬ ∀ i, bad i v e)
    (room : v * L ^ Fintype.card I ≤ w) :
    ∃ i k, k < Fintype.card I ∧ ∃ e : Map E (v * L ^ (k+1)) w,
      ∀ g : Map E (v * L ^ k) (v * L ^ (k+1)),
        ¬ bad i _ (fun j => (g j).trans (e j)) := by
  by_contra! failure
  have size : v * L ^ (0 + (univ : Finset I).card) ≤ w := by simpa using room
  obtain ⟨f,h⟩ := descend bad down failure univ 0 (by simp) (fun _ => Fin.castLEEmb size)
  have finish (n : ℕ) (eq : n = v) (g : Map E n w)
      (all : ∀ i ∈ (univ : Finset I), bad i n g) : False := by
    subst n
    exact exclude g (fun i => all i (mem_univ _))
  exact finish _ (by simp) f h

/-- Every further restriction retains *all* scheduled ranks, charged
against the allowance assigned before any restrictions. -/
theorem robust (time : J → ℕ) (F : I → Ends (J × D) (Fin w) → K)
    (eq : ∀ z, agree K z = ∑ i, F i z) (budget : I → ℕ)
    (pos : 0 < v) (small : ∑ i, budget i < v ^ Fintype.card D)
    (room : v * L ^ Fintype.card I ≤ w) :
    ∃ i k, k < Fintype.card I ∧ ∃ e : Map (J × D) (v * L ^ (k+1)) w,
      ∀ g : Map (J × D) (v * L ^ k) (v * L ^ (k+1)),
        ∀ a j s B, ReadAt time a j s B →
          budget i < cutRank a (pull g (pull e (F i))) := by
  let bad (i : I) (n : ℕ) (e : Map (J × D) n w) : Prop :=
    ∃ a j s B, ReadAt time a j s B ∧ cutRank a (pull e (F i)) ≤ budget i
  have down (i : I) (n m : ℕ) (e : Map (J × D) n w) (g : Map (J × D) m n)
      (h : bad i n e) : bad i m (fun j => (g j).trans (e j)) := by
    obtain ⟨a,j,s,B,read,le⟩ := h
    exact ⟨a,j,s,B,read,(monotone g a (pull e (F i))).trans le⟩
  have exclude (e : Map (J × D) v w) : ¬ ∀ i, bad i v e := by
    intro all
    obtain ⟨i,high⟩ := common_subtotal time (fun i => pull e (F i)) (total F eq e)
      pos budget small
    obtain ⟨a,j,s,B,read,le⟩ := all i
    exact (not_lt_of_ge le) (high a j s B read)
  obtain ⟨i,k,hk,e,good⟩ := persistent bad down exclude room
  refine ⟨i,k,hk,e,fun g a j s B read => ?_⟩
  exact lt_of_not_ge fun le => good g ⟨a,j,s,B,read,le⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Box
