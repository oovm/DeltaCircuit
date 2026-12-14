import DeltaCircuitAlgebraicComplexity.ValiantSweepCompletion

/-! The same partner has expensive full overlap and expensive wrong
part. If the wrong part of the overlap itself is cheap, the two terms
must share many legal paths. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {d m n t h : ℕ}
  {c e : Side} {f g : Ports Q d → K}

theorem unchanged_high {B : ℕ} (res : Resists f c n B) : Expensive f c n := by
  apply res f (fun _ _ => rfl)
  simp [changed]

theorem erase_alternative {B : ℕ} (res : Resists f c n B) :
    Expensive (wrongPart f) c n ∨ B < (live line f).card := by
  by_cases few : (live line f).card ≤ B
  · left
    apply res (wrongPart f) (fun z off => ite_eq_left off)
    apply le_trans _ few
    apply card_le_card
    intro x hx
    have diag : ¬ Off (line x) := fun t => t rfl
    have ne : f (line x) ≠ wrongPart f (line x) := (mem_filter.mp hx).2
    rw [wrongPart,ite_eq_right diag] at ne
    exact mem_filter.mpr ⟨mem_univ _,ne⟩
  · exact Or.inr (lt_of_not_ge few)

theorem both_high (a : Q) (root : c 0 = true) (large : m ≤ (boundary c d).card)
    (wide : m ≤ (boundary e d).card)
    (one : Separated (fun x y => f (join c x y)) 1)
    (exchange : ∀ x y, g (join e x y) * g (join e y x) = g x * g y)
    (res : Resists (f * g) c n ((readCost n + 1) * Fintype.card Q ^ (d-m))) :
    Expensive (wrongPart g) c n := by
  rcases erase_alternative res with costly | many
  · intro r low
    have eq : wrongPart (f * g) = f * wrongPart g := by
      funext z
      by_cases h : Off z <;> simp [wrongPart,h]
    rw [eq] at costly
    simpa only [one_mul] using costly (1*r) (one.mul low)
  · apply wrong_expensive a root large wide exchange
    apply many.trans_le
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,right_ne_zero_of_mul (mem_filter.mp hx).2⟩

def BothTable (K : Type) [Field K] (d m h t : ℕ) (a b : Q) : Prop :=
  ∃ (g : Atom d t → Ports Q d → K) (i : Atom d t), Pure g ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z) ∧
    (∃ c, Fits i c ∧ c 0 = true ∧ m ≤ (boundary c d).card) ∧
    ∀ c, Fits i c → c 0 = true → m ≤ (boundary c d).card →
      ∃ j, i ≠ j ∧ Resists (g i * g j) c (Fintype.card Q ^ h)
          ((readCost (Fintype.card Q ^ h) + 1) * Fintype.card Q ^ (d-m)) ∧
        Expensive (g j) c (Fintype.card Q ^ h) ∧
        Expensive (wrongPart (g j)) c (Fintype.card Q ^ h) ∧
        ∀ e, Fits j e → h < transfer d c e

theorem formula_both [DecidableEq Q] {a b : Q}
    (small : Formula (entry K (List.range (d+1)) a b) (2^t))
    (long : 2^m < 2*(d+1)) (hd : m ≤ d)
    (few : allowance d t ^ 2 * (Fintype.card Q ^ h + (readCost (Fintype.card Q ^ h) + 1)) <
      Fintype.card Q ^ m) :
    BothTable K d m h t a b := by
  obtain ⟨g,pure,eq⟩ := atom_expansion (products_of_formula List.nodup_range (by simp) small)
  have bound := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (atom_count d t) 2)).trans_lt few
  obtain ⟨i,hi⟩ := resistant_overlap eq hd bound
  obtain ⟨c,hc,root⟩ := oriented t long
  have wide (j : Atom d t) : m ≤ (boundary (c j.1) d).card := by
    rw [← across_card]
    exact (hc j.1).2
  refine ⟨g,i,pure,eq,⟨c i.1,(hc i.1).1,root _,wide i⟩,?_⟩
  intro u ok start large
  obtain ⟨j,res⟩ := hi u start large
  obtain ⟨ne,big,far⟩ := partner_far a pure ok (unchanged_high res)
  exact ⟨j,ne,res,big,both_high a start large (wide j) (pure i u ok)
    (atom_exchange pure (i := j) (hc j.1).1) res,far⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
