import DeltaCircuitQueryComplexity.ProbeSeparation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

namespace DeltaCircuit.QueryComplexity

open DeltaCircuit.Budget DeltaCircuit.Probe

variable {X Q D : Type} {answer : Q → X → Bool} {f : X → Bool} {b : ℕ}

/-- All questions are chosen before the first answer. Decoding is unrestricted. -/
def Fixed (answer : Q → X → Bool) (f : X → Bool) (b : ℕ) : Prop :=
  ∃ (m : ℕ) (_ : m ≤ b) (qs : Fin m → Q),
    ∀ x y, (∀ i, answer (qs i) x = answer (qs i) y) → f x = f y

theorem fixed_run (answer : Q → X → Bool) (qs : List Q) :
    Run (Ask answer) (fun _ => []) (fun x => qs.map (fun q => answer q x)) qs.length := by
  induction qs with
  | nil => exact .initial
  | cons q qs ih => exact ih.extend ⟨rfl, fun _ => q, fun _ => rfl⟩

theorem Fixed.adaptive (h : Fixed answer f b) : Computes answer f b := by
  obtain ⟨m, bound, qs, ok⟩ := h
  let tape := (List.finRange m).map qs
  refine ⟨_, _, fixed_run answer tape, (decodes_iff _ _).mpr ?_, by simpa [tape]⟩
  intro x y eq
  apply ok
  intro i
  exact List.map_inj_left.mp (show tape.map (fun q => answer q x) =
    tape.map (fun q => answer q y) from eq) (qs i) (List.mem_map.mpr ⟨i, by simp, rfl⟩)

/-- A collision on one query survives every common input perturbation. -/
def Stable (answer : Q → X → Bool) (shift : D → X → X) : Prop :=
  ∀ q x y, answer q x = answer q y → ∀ δ, answer q (shift δ x) = answer q (shift δ y)

def responses (shift : D → X → X) (f : X → Bool) (x : X) (δ : D) :=
  f (shift δ x) != f x

theorem Fixed.pointed_bound [Fintype X] (h : Fixed answer f b) {shift : D → X → X}
    (stable : Stable answer shift)
    (separates : Function.Injective (fun x => (f x, responses shift f x))) :
    Fintype.card X ≤ 2^b := by
  obtain ⟨m, bound, qs, ok⟩ := h
  let transcript (x : X) (i : Fin m) := answer (qs i) x
  have inj : Function.Injective transcript := by
    intro x y eq
    have sameAns : ∀ i, answer (qs i) x = answer (qs i) y := congrFun eq
    apply separates
    refine Prod.ext (ok x y sameAns) ?_
    change responses shift f x = responses shift f y
    funext δ
    have move := ok (shift δ x) (shift δ y) (fun i => stable _ _ _ (sameAns i) δ)
    unfold responses
    rw [move, ok x y sameAns]
  have card := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at card
  exact card.trans (Nat.pow_le_pow_right (by decide) bound)

theorem Fixed.response_bound [Fintype X] (h : Fixed answer f b) {shift : D → X → X}
    (stable : Stable answer shift) (separates : Function.Injective (responses shift f)) :
    Fintype.card X ≤ 2^b :=
  h.pointed_bound stable (fun _ _ eq => separates (congrArg Prod.snd eq))

end DeltaCircuit.QueryComplexity
