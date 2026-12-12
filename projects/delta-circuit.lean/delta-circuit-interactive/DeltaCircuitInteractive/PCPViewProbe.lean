import DeltaCircuitInteractive.PCPViewPair

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

abbrev AlphabetSize (d q t : ℕ) := Fintype.card (Report d q t)
abbrev Check (P : Type) (d t : ℕ) := (P × Fin d) × Pair d t

/-- The two endpoints are chosen before either report is opened. -/
noncomputable def probe (G : Regular P d q) (s u : Fin (t+1)) :
    Instance P (Check P d t) (AlphabetSize d q t) :=
  fun p =>
    let b := p.1
    let i := shifted s p.2.1.1
    let j := shifted u p.2.2.1
    let unpack := (Fintype.equivFin (Report d q t)).symm
    ⟨reporter G b.1 i p.2.1.2, reporter G (G.step b.2 b.1) j p.2.2.2,
      fun L R => G.test b.1 b.2 (unpack L i (initial i p.2.1.2))
        (unpack R j (initial j p.2.2.2))⟩

theorem probe_exact (G : Regular P d q) (s u : Fin (t+1))
    (r : P → Report d q t) (p : Check P d t) :
    (!(probe G s u p).passes (fun x => Fintype.equivFin _ (r x))) =
      rejects G r p.1 s u p.2 := by
  simp only [probe, Edge.passes, Equiv.symm_apply_apply, rejects, readAt, opinion]

theorem probe_sat (G : Regular P d q) (s u : Fin (t+1)) (sat : Sat G.graph) :
    Sat (probe G s u) := by
  obtain ⟨a, ok⟩ := sat
  refine ⟨fun x => Fintype.equivFin (Report d q t) (honest G a x), fun p => ?_⟩
  have h := probe_exact G s u (honest G a) p
  rw [honest_rejects, failed, ok] at h
  simpa using h

variable [Fintype P]

theorem probe_size (P : Type) [Fintype P] (d t : ℕ) :
    Fintype.card (Check P d t) = Fintype.card P * d * (2 * (t * d^(3*t)))^2 := by
  simp [Check, Pair, Sample, Tape, Fintype.card_prod, Nat.mul_assoc, sq]

theorem probe_decode [NeZero q] (G : Regular P d q) (s u : Fin (t+1))
    (label : P → Fin (AlphabetSize d q t)) :
    ∃ a, violated G.graph a * Fintype.card (Pair d t) ≤
      4*q^2 * violated (probe G s u) label := by
  let r := fun x => (Fintype.equivFin (Report d q t)).symm (label x)
  obtain ⟨a, win⟩ := decode_exists G r
  refine ⟨a, (decoded_violations G win s u).trans ?_⟩
  apply Nat.mul_le_mul_left
  apply weight_mono
  intro p hp
  have h := probe_exact G s u r p
  simp only [r, Equiv.apply_symm_apply] at h
  exact h.trans hp

theorem probe_iff [NeZero q] (G : Regular P d q) (hd : 0 < d) (ht : 0 < t)
    (s u : Fin (t+1)) : Sat (probe G s u) ↔ Sat G.graph := by
  refine ⟨?_, probe_sat G s u⟩
  rintro ⟨label, ok⟩
  obtain ⟨a, ha⟩ := probe_decode G s u label
  rw [(violated_zero_iff _ _).mpr ok, Nat.mul_zero] at ha
  have size : 0 < Fintype.card (Sample d t) := by
    rw [sample_size]
    exact Nat.mul_pos (by decide) (Nat.mul_pos ht (pow_pos hd _))
  have pos : 0 < Fintype.card (Pair d t) := by
    rw [Fintype.card_prod]
    exact Nat.mul_pos size size
  refine ⟨a, (violated_zero_iff _ _).mp ?_⟩
  exact (Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_right (by rw [Nat.zero_mul]; exact ha) pos))

theorem probe_far [NeZero q] (G : Regular P d q) (s u : Fin (t+1))
    {a b : ℕ} (far : Far G.graph a b) :
    Far (probe G s u) a (b * (4*q^2)) := by
  intro label
  obtain ⟨v, hv⟩ := probe_decode G s u label
  rw [Fintype.card_prod, ← Nat.mul_assoc, Nat.mul_assoc b]
  exact (Nat.mul_le_mul_right _ (far v)).trans
    ((Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left _ hv))

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
