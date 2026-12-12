import DeltaCircuitInteractive.PCPLogConflict
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Card

namespace DeltaCircuit.Interactive.PCP.Strategy

open Finset

variable {A X R : Type} [DecidableEq A] {q : ℕ} (P : Strategy X A R q) (x : X)

def accepting (r : R) : List (Log A) :=
  (P.plan x r).logs.filter fun t => !clash t t && P.read x r (t.map Prod.snd)

theorem mem_accepting {r : R} {t : Log A} :
    t ∈ P.accepting x r ↔
      ∃ w, (P.plan x r).play w = t ∧ P.verifier.accept x r w = true := by
  simp only [accepting, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨ht, ok, pass⟩
    obtain ⟨w, rfl⟩ := (realizable_iff ht).mp ok
    exact ⟨w, rfl, pass⟩
  · rintro ⟨w, rfl, pass⟩
    have ht := (P.plan x r).play_mem w
    exact ⟨ht, (realizable_iff ht).mpr ⟨w, rfl⟩, pass⟩

theorem accepting_length (r : R) : (P.accepting x r).length ≤ 2^q := by
  refine (List.length_filter_le _ _).trans ?_
  rw [Schedule.logs_length]
  exact Nat.pow_le_pow_right (by decide) (P.bound x r)

theorem accepting_width {r : R} {t : Log A} (ht : t ∈ P.accepting x r) :
    t.length ≤ q := by
  have mem : t ∈ (P.plan x r).logs := (List.mem_filter.mp ht).1
  exact (Schedule.log_length mem).le.trans (P.bound x r)

/-- Tape identity survives even if two schedules and all their logs agree. -/
abbrev Node := Σ r : R, ↥(P.accepting x r).toFinset

theorem node_spec (v : P.Node x) :
    ∃ w, (P.plan x v.1).play w = v.2.val ∧ P.verifier.accept x v.1 w = true :=
  (P.mem_accepting x).mp (List.mem_toFinset.mp v.2.property)

theorem node_bound [Fintype R] : Fintype.card (P.Node x) ≤ Fintype.card R * 2^q := by
  unfold Node
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : R, 2^q := sum_le_sum fun r _ => by
      rw [Fintype.card_coe]
      exact (List.toFinset_card_le _).trans (P.accepting_length x r)
    _ = _ := by simp

end DeltaCircuit.Interactive.PCP.Strategy
