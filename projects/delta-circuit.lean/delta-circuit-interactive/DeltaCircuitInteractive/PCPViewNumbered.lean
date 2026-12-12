import DeltaCircuitInteractive.PCPExpansionNumbering
import DeltaCircuitInteractive.PCPViewDoubling
import DeltaCircuitInteractive.PCPCoinTapes

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud Cloud.Expansion

variable {V R : Type} {m q t : ℕ}

/-- Use the actual cardinality in dependent types without searching for a bijection. -/
def exactIndex [Fintype R] (e : R ≃ Fin m) : R ≃ Fin (Fintype.card R) :=
  e.trans (finCongr ((Fintype.card_congr e).trans (Fintype.card_fin m)).symm)

def linkIndex [Fintype R] (e : R ≃ Fin m) (q : ℕ) :
    Link R q ≃ Fin (Fintype.card (Link R q)) :=
  exactIndex (Coins.product (Coins.tapeIndex e q) (Equiv.refl (Fin 9)))

def portIndex (e : R ≃ Fin m) : Port R ≃ Fin (m*2) :=
  Coins.product e finTwoEquiv.symm

def checkIndex [Fintype R] (e : R ≃ Fin m) (d t : ℕ) :
    Check R d t ≃ Fin (Fintype.card (Check R d t)) :=
  exactIndex (Coins.product (Coins.product e (Equiv.refl (Fin d)))
    (Coins.product (sampleIndex d t) (sampleIndex d t)))

def roundIndex [Fintype R] (e : R ≃ Fin m) (q t : ℕ) :
    RoundLink R q t ≃ Fin (Fintype.card (RoundLink R q t)) :=
  linkIndex (checkIndex (portIndex e) 68 t) (AlphabetSize 68 q t)

variable [Fintype R] [DecidableEq V]

def compileRound (p : Generator) (E : Instance V R q) (e : R ≃ Fin m) (t : ℕ) :
    Instance (RoundVertex R q t) (RoundLink R q t) 512 :=
  shrink (power (lazyWalk (numberedGraph p E (portIndex e))) (flip 17) t)

theorem compileRound_spec [Fintype V] [NeZero q] {p : Generator} (hp : Valid p)
    (E : Instance V R q) (e : R ≃ Fin m) (ht : 0 < t) :
    let F := compileRound p E e t
    (Sat F ↔ Sat E) ∧
      ∀ a b, Far E a b → Far F (min ((t+1)*a) (b*1088)) (1728*(b*1088*loss q 68 8)) := by
  let G := numberedGraph p E (portIndex e)
  obtain ⟨cut, sat, _, gap⟩ := numbered_spec hp E (portIndex e)
  have : NeZero (AlphabetSize 68 q t) := ⟨(alphabet_pos 68 t).ne'⟩
  have rev := reversible G
  have exp := lazy_expands G (c := 8) cut
  let W := power (lazyWalk G) (flip 17) t
  refine ⟨(shrink_iff W).trans ((power_iff _ _ rev (by decide) ht).trans
    ((lazy_iff G).trans sat)), fun a b h => shrink_far W ?_⟩
  have far : Far (lazyWalk G).graph a (b*1088) := by
    rw [show b*1088 = b*544*2 by ring]
    exact lazy_far G (gap a b h)
  exact power_far _ rev (by decide) (by decide : 0 < 8) rfl (lazy_holds G) exp far t

theorem compile_double [Fintype V] [NeZero q] {p : Generator} (hp : Valid p)
    (E : Instance V R q) (e : R ≃ Fin m) :
    let F := compileRound p E e (2*overhead q)
    (Sat F ↔ Sat E) ∧ ∀ a b, Far E a (overhead q*b) →
      Far F (min (2*a) b) (overhead q*b) := by
  obtain ⟨sat, gap⟩ := compileRound_spec hp E e (Nat.mul_pos (by decide : 0 < 2) (overhead_pos q))
  exact ⟨sat, fun _ _ h => pay (q := q) _ (gap _ _ h)⟩

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
