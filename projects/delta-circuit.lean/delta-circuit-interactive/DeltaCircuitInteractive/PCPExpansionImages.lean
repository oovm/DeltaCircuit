import DeltaCircuitInteractive.PCPExpansionCounting
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Powerset

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

variable {P : Type} [Fintype P] [DecidableEq P]

def target (s : Finset P) (p : Equiv.Perm P) := s.map p.toEmbedding

def trapped (s u : Finset P) : Finset (Equiv.Perm P) :=
  univ.filter fun p => target s p ∈ u.powersetCard s.card

theorem equal_fibers (s a b : Finset P) (h : a.card = b.card) :
    #{p : Equiv.Perm P | target s p = a} = #{p : Equiv.Perm P | target s p = b} := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq a b h
  let change : Equiv.Perm (Equiv.Perm P) :=
    ⟨fun p => p.trans e, fun p => p.trans e.symm,
      fun p => by ext; simp, fun p => by ext; simp⟩
  refine card_bijective change change.bijective fun p => ?_
  simp only [mem_filter, mem_univ, true_and, ← he]
  change target s p = a ↔ target s (p.trans e) = a.map e.toEmbedding
  have comp : target s (p.trans e) = (target s p).map e.toEmbedding := by
    rw [target, target, map_map]; rfl
  rw [comp, (Finset.map_injective e.toEmbedding).eq_iff]

theorem trapped_count (s u : Finset P) :
    (trapped s u).card = u.card.choose s.card * #{p : Equiv.Perm P | target s p = s} := by
  rw [trapped, ← sum_card_fiberwise_eq_card_filter, ← card_powersetCard]
  exact sum_const_nat fun a ha => equal_fibers s a s (mem_powersetCard.mp ha).2

theorem trapped_ratio (s u : Finset P) :
    (Fintype.card P).choose s.card * (trapped s u).card =
      u.card.choose s.card * Fintype.card (Equiv.Perm P) := by
  have all : trapped s univ = univ := by
    ext p
    simp [trapped, target, mem_powersetCard]
  have count := trapped_count s univ
  rw [all, card_univ, card_univ] at count
  rw [trapped_count, count, Nat.mul_left_comm]

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
