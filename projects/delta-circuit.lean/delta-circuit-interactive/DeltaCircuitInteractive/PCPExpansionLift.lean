import DeltaCircuitInteractive.PCPExpansionLocalIndex

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

open Walk

variable {m r t : ℕ}

def walkBase (p : Family (Fin m)) : Regular (Fin m) 8 1 where
  step := p
  test _ _ _ _ := true

/-- Only a bounded set of seed tables is available to the lift. -/
abbrev Seeds (D : ℕ) := ∀ n : ℕ, n ≤ D+1 → Seed.Tuple (Fin n)

def localPorts (extra : Fin r ↪ Fin m) (seeds : Seeds (32^t)) (v : Fin m) :
    Seed.Tuple (Group (parent (d := 32) (t := t) extra) v) :=
  relabel (localIndex extra v)
    (seeds _ (Nat.add_le_add_left (residual_le_one extra v) _))

def liftFamily (extra : Fin r ↪ Fin m) (p : Family (Fin m)) (seeds : Seeds (32^t)) :
    Family (Fin (m * 32^t + r)) :=
  relabel (paddedIndex m r 32 t).symm
    (combine (internal (parent extra) (localPorts extra seeds))
      (crossing (lazyWalk (walkBase p)) (Fin r) t))

theorem lift_cut (extra : Fin r ↪ Fin m) {p : Family (Fin m)} (hp : CutBound p 16)
    {seeds : Seeds (32^t)} (hs : ∀ n h, CutBound (seeds n h) 4)
    (long : 15 * scale 32 8 ≤ t) (many : 8 ≤ 32^t) :
    CutBound (liftFamily extra p seeds) 16 := by
  apply relabel_cut
  apply grouped_cut
  · exact fun v => relabel_cut _ (hs _ _)
  · have exp : CutBound (lazyWalk (walkBase p)).step 8 := lazy_expands _ hp
    exact padded_coarse _ extra (by decide) (by decide : 0 < 8) rfl
      (lazy_holds (walkBase p)) exp long (inject_pad extra many)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
