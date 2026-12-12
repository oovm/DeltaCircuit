import DeltaCircuitInteractive.PCPLabelBlock

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet

open BLR Finset

variable {V R : Type} {q : ℕ}

theorem Edge.loss_bound (e : Edge V q) (w : V × Cube q → Bool) (label : V → Fin q)
    (nearest : ∀ v i, errors (fun r => w (v,r)) (label v) ≤ errors (fun r => w (v,r)) i)
    (bad : e.passes label = false) : 2 * 2^q ≤ 8 * e.block.loss w := by
  rcases e.block.loss_spec w with full | ⟨g, lin, ok, cost⟩
  · rw [full]
    omega
  obtain ⟨j, hj, eq⟩ := selector_decode e.legal lin ok
  rw [← cost, funext eq, e.port_errors]
  by_cases h : label e.left = ((labels q) j).1
  · have ne : label e.right ≠ ((labels q) j).2 := by
      intro hr
      rw [passes, h, hr] at bad
      exact Bool.false_ne_true (bad.symm.trans hj)
    have dist := disagreement ne _ (nearest e.right _)
    omega
  · have dist := disagreement h _ (nearest e.left _)
    omega

/-- Index edges by occurrences. This includes parallel edges and loops. -/
abbrev Instance (V R : Type) (q : ℕ) := R → Edge V q

variable (E : Instance V R q)

def Sat : Prop := ∃ label, ∀ r, (E r).passes label = true

def blocks := fun r => (E r).block

theorem fits (sat : Sat E) : Composition.Fits (blocks E) := by
  obtain ⟨label, ok⟩ := sat
  exact ⟨fun p => p.2 (label p.1), fun r => (E r).realize label (ok r)⟩

variable [Fintype R]

def violated (label : V → Fin q) : ℕ := weight fun r => !(E r).passes label

theorem decode_bound [NeZero q] (w : V × Cube q → Bool) :
    ∃ label, violated E label * (2 * 2^q) ≤ 8 * ∑ r, ((blocks E) r).loss w := by
  obtain ⟨label, nearest⟩ := decode_exists w
  refine ⟨label, ?_⟩
  rw [violated, weight, sum_mul, mul_sum]
  refine sum_le_sum fun r _ => ?_
  dsimp only [blocks]
  cases h : (E r).passes label with
  | true => simp [bit]
  | false => simpa only [Bool.not_false, bit, ite_true, one_mul] using
      (E r).loss_bound w label nearest h

def Far (a b : ℕ) : Prop := ∀ label, a * Fintype.card R ≤ b * violated E label

theorem robust [NeZero q] {a b : ℕ} (far : Far E a b) :
    Composition.Robust a (8*b) (blocks E) := by
  intro w
  obtain ⟨label, h⟩ := decode_bound E w
  rw [← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right _ (far label)).trans ?_
  rw [Nat.mul_assoc, Nat.mul_comm 8 b, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet
