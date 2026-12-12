import DeltaCircuitInteractive.PCPExpansionEscape
import DeltaCircuitInteractive.PCPExpansionFibers
import DeltaCircuitInteractive.PCPViewRoute

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

open Walk

variable {P Z : Type} {d q t : ℕ}

abbrev Paths (P : Type) (d t : ℕ) := P × (Fin t → Fin d)
abbrev Padded (P Z : Type) (d t : ℕ) := Paths P d t ⊕ Z

def parent (extra : Z → P) : Padded P Z d t → P := Sum.elim Prod.fst extra

def cross (G : Regular P d q) (t : ℕ) : Equiv.Perm (Paths P d t) where
  toFun z := (Walk.View.route G t z.2 z.1, z.2)
  invFun z := ((Walk.View.route G t z.2).symm z.1, z.2)
  left_inv z := by simp
  right_inv z := by simp

def crossing (G : Regular P d q) (Z : Type) (t : ℕ) : Equiv.Perm (Padded P Z d t) :=
  Equiv.sumCongr (cross G t) (Equiv.refl Z)

variable [Fintype P] [Fintype Z]

theorem crossing_count (G : Regular P d q) (extra : Z → P) (t : ℕ) (B : P → Bool) :
    outgoingCount (crossing G Z t) (B ∘ parent extra) =
      between G B (fun x => !B x) t := by
  rw [outgoingCount, Fintype.sum_sum_type]
  have zero (z : Z) : bit ((B ∘ parent (d := d) (t := t) extra) (.inr z) &&
      !(B ∘ parent extra) (crossing G Z t (.inr z))) = 0 := by
    change bit (B (extra z) && !B (extra z)) = 0
    cases B (extra z) <;> rfl
  rw [sum_eq_zero (s := univ) (fun z _ => zero z), add_zero]
  refine sum_congr rfl fun z _ => ?_
  change bit (B z.1 && !B (Walk.View.route G t z.2 z.1)) =
    bit (B z.1 && !B (endpoint G t z.2 z.1))
  rw [Walk.View.route_eq]

theorem parent_mass (extra : Z → P) (d t : ℕ) (B : P → Bool) :
    weight (B ∘ parent (d := d) (t := t) extra) = d^t * weight B + weight (B ∘ extra) := by
  rw [weight, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine congrArg (· + weight (B ∘ extra)) ?_
  change (∑ x : P, ∑ _ : Fin t → Fin d, bit (B x)) = _
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
    ← mul_sum, weight]

theorem padded_coarse (G : Regular P d q) (extra : Z → P) {k c : ℕ}
    (hd : 0 < d) (hc : 0 < c) (half : k+k = d) (hold : Holds G k)
    (exp : CutBound G.step c) (long : 15 * scale d c ≤ t)
    (pad : ∀ B : P → Bool, 8 * weight (B ∘ extra) ≤ d^t * weight B) (B : P → Bool) :
    min (weight (B ∘ parent (d := d) (t := t) extra))
      (weight (fun x : Padded P Z d t => !B (parent extra x))) ≤
      3 * outgoingCount (crossing G Z t) (B ∘ parent extra) := by
  have one (A : P → Bool) (small : weight A ≤ weight (fun x => !A x)) :
      weight (A ∘ parent (d := d) (t := t) extra) ≤ 3 * outgoingCount (crossing G Z t) (A ∘ parent extra) := by
    rw [parent_mass, crossing_count]
    have h := escape G hd hc half hold exp long A small
    rw [Nat.mul_assoc] at h
    have z := pad A
    omega
  rcases le_total (weight B) (weight (fun x => !B x)) with small | small
  · exact (min_le_left _ _).trans (one B small)
  · rw [← flip_exits (crossing G Z t) (B ∘ parent extra)]
    exact (min_le_right _ _).trans (one (fun x => !B x) (by simpa using small))

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
