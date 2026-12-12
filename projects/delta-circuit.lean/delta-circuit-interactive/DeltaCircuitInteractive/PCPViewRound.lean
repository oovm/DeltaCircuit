import DeltaCircuitInteractive.PCPViewGap

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

variable {V R : Type}

/-- Number of checks in the powered instance per original edge. -/
def walkFactor (t : ℕ) := 136 * (2 * (t * 68^(3*t)))^2

def expansionFactor (q t : ℕ) :=
  let Q := AlphabetSize 68 q t
  walkFactor t * 2^(3 + Q + 4*(Q*Q)) * 9

abbrev RoundVertex (R : Type) (q t : ℕ) :=
  Vertex (Port R) (Check (Port R) 68 t) (AlphabetSize 68 q t)

abbrev RoundLink (R : Type) (q t : ℕ) :=
  Link (Check (Port R) 68 t) (AlphabetSize 68 q t)

theorem alphabet_pos [NeZero q] (d t : ℕ) : 0 < AlphabetSize d q t := by
  apply Fintype.card_pos_iff.mpr
  exact ⟨fun _ _ => 0⟩

theorem round_size [Fintype R] (q t : ℕ) :
    Fintype.card (RoundLink R q t) = Fintype.card R * expansionFactor q t := by
  rw [link_count, probe_size, show Fintype.card (Port R) = Fintype.card R * 2 by
    simp [Port, Fintype.card_prod]]
  unfold expansionFactor walkFactor
  dsimp only
  ring

/-- The same graph has perfect completeness and the amplified gap for
every lower bound on the original error. -/
theorem one_round [Fintype V] [Fintype R] [NeZero q] (E : Instance V R q) (ht : 0 < t) :
    ∃ F : Instance (RoundVertex R q t) (RoundLink R q t) 512,
      (Sat F ↔ Sat E) ∧
      ∀ a b, Far E a b → Far F (min ((t+1)*a) (b*1088)) (1728*(b*1088*loss q 68 8)) := by
  obtain ⟨G, _, exp, rev, sat, _, gap⟩ := prepared E
  let H : Regular (Port R) 68 q := lazyWalk G
  have : NeZero (AlphabetSize 68 q t) := ⟨(alphabet_pos 68 t).ne'⟩
  let W := power H (flip 17) t
  refine ⟨shrink W, (shrink_iff W).trans ((power_iff H (flip 17) rev (by decide) ht).trans sat),
    fun a b far => shrink_far W ?_⟩
  exact power_far H rev (by decide) (by decide : 0 < 8) rfl (lazy_holds G) exp (gap a b far) t

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
