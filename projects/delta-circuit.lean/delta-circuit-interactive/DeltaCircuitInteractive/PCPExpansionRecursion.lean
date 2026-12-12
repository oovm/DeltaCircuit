import DeltaCircuitInteractive.PCPExpansionLift
import DeltaCircuitInteractive.PCPExpansionCycle

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

open Walk

variable {n D t : ℕ}

theorem remainder_fits (many : 8 ≤ D) (large : D*D ≤ n) : n % D ≤ n / D := by
  have hp : 0 < D := by omega
  exact (Nat.mod_lt n hp).le.trans ((Nat.le_div_iff_mul_le hp).mpr large)

def spare (many : 8 ≤ D) (large : D*D ≤ n) : Fin (n % D) ↪ Fin (n / D) :=
  Fin.castLEEmb (remainder_fits many large)

theorem quotient_lt (many : 8 ≤ D) (large : D*D ≤ n) : n / D < n :=
  Nat.div_lt_self ((Nat.mul_pos (by omega : 0 < D) (by omega : 0 < D)).trans_le large)
    (by omega)

/-- The only calls to exhaustive search have bounded input types. -/
abbrev Bases (D : ℕ) := ∀ n : ℕ, n < D*D → Family (Fin n)

def grow (many : 8 ≤ 32^t) (base : Bases (32^t)) (seeds : Seeds (32^t))
    (n : ℕ) : Family (Fin n) :=
  if h : 32^t * 32^t ≤ n then
    let smaller := grow many base seeds (n / 32^t)
    relabel (finCongr (show n / 32^t * 32^t + n % 32^t = n by rw [Nat.mul_comm, Nat.div_add_mod]).symm)
      (liftFamily (spare many h) smaller seeds)
  else base n (Nat.lt_of_not_ge h)
termination_by n
decreasing_by exact quotient_lt many h

theorem grow_valid (many : 8 ≤ 32^t) {base : Bases (32^t)} {seeds : Seeds (32^t)}
    (hb : ∀ n h, CutBound (base n h) 16) (hs : ∀ n h, CutBound (seeds n h) 4)
    (long : 15 * scale 32 8 ≤ t) : Valid (grow many base seeds) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [grow]
    split
    next h =>
      apply relabel_cut
      exact lift_cut _ (ih _ (quotient_lt many h)) hs long many
    next h => exact hb _ _

def radius := 15 * scale 32 8

theorem radius_many : 8 ≤ 32^radius := by
  have h : 1 ≤ radius := Nat.mul_pos (by decide) (scale_pos (by decide) (by decide))
  exact (show 8 ≤ 32^1 by decide).trans (Nat.pow_le_pow_right (by decide) h)

def recursiveFamily : Generator :=
  grow radius_many (fun m _ => reference m) (fun m _ => Seed.select m)

theorem recursive_valid : Valid recursiveFamily :=
  grow_valid radius_many (base := fun m _ => reference m) (seeds := fun m _ => Seed.select m)
    (fun m _ => reference_valid m) (fun m _ => Seed.select_cut m) le_rfl

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
