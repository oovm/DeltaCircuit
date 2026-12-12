import DeltaCircuit.ResponseCapacity
import DeltaCircuitBooleanComplexity.TransparentLowerBound
import DeltaCircuitBooleanComplexity.Parity

namespace DeltaCircuit.BooleanComplexity

variable {c : Circuit Bool Bool booleanSpecification} {port : Fin c.outputs.length}

/-- The row indexed by x records responses to all XOR probes, not just their number. -/
def differenceRow {m : Nat} (f : (Fin m → Bool) → Bool) (x d : Fin m → Bool) : Bool :=
  f (fun i => x i != d i) != f x

theorem differenceRow_factors {f} (gates : c.IsExact booleanSpecification.perturbValue)
    (computes : ComputesAt c port f) : FactorsThrough (differenceRow f) c.mixRecord := by
  apply c.response_factors _ (fun dy => dy port)
  intro x d y dy run
  obtain ⟨base, shifted⟩ := c.twoRunSound gates run
  change c.Semantics (fun i => x i != d i) (fun k => y k != dy k) at shifted
  unfold differenceRow
  rw [← computes _ _ shifted, ← computes _ _ base]
  cases y port <;> cases dy port <;> rfl

/-- Every distinguishable base point costs space in the record of mixed-gate input values. -/
theorem inputs_le_mixPorts {f} (gates : c.IsExact booleanSpecification.perturbValue)
    (computes : ComputesAt c port f) (distinct : Function.Injective (differenceRow f)) :
    c.inputs ≤ Nat.card c.MixPort := by
  classical
  have inj := (differenceRow_factors gates computes).injective_of_separating distinct
  have bound : 2 ^ c.inputs ≤ 2 ^ Fintype.card c.MixPort := by
    simpa using Fintype.card_le_of_injective _ inj
  simpa [Nat.card_eq_fintype_card] using (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

def dot {n : Nat} (a b : Fin n → Bool) : Bool := parity n (fun i => a i && b i)

private theorem dot_comm {n : Nat} (a b : Fin n → Bool) : dot a b = dot b a := by
  simp only [dot, Bool.and_comm]

private theorem dot_flip {n : Nat} (a b : Fin n → Bool) (i : Fin n) :
    (dot (flipInput a i) b != dot a b) = b i := by
  unfold dot
  cases h : b i with
  | false =>
    have terms : (fun k => flipInput a i k && b k) = (fun k => a k && b k) := by
      funext k
      by_cases e : k = i <;> simp [flipInput, e, h]
    simp [terms]
  | true =>
    have terms : (fun k => flipInput a i k && b k) = flipInput (fun k => a k && b k) i := by
      funext k
      by_cases e : k = i <;> simp [flipInput, e, h]
    rw [terms, parity_flip]
    cases parity n (fun k => a k && b k) <;> rfl

variable {m n : Nat} (slot : Fin n × Bool ≃ Fin m)

def pairedDot (x : Fin m → Bool) : Bool :=
  dot (fun i => x (slot (i,false))) (fun i => x (slot (i,true)))

private def unitProbe (p : Fin m) (k : Fin m) : Bool := decide (k = p)

/-- Flipping either input of a pair reads the other input in the output difference. -/
theorem pairedDot_probe (x : Fin m → Bool) (i : Fin n) (side : Bool) :
    differenceRow (pairedDot slot) x (unitProbe (slot (i,side))) = x (slot (i,!side)) := by
  have changed (s : Bool) :
      (fun j => x (slot (j,s)) != unitProbe (slot (i,s)) (slot (j,s))) =
        flipInput (fun j => x (slot (j,s))) i := by
    funext j
    by_cases h : j = i <;> simp [unitProbe, flipInput, h]
  have kept (s t : Bool) (ne : s ≠ t) :
      (fun j => x (slot (j,s)) != unitProbe (slot (i,t)) (slot (j,s))) =
        (fun j => x (slot (j,s))) := by
    funext j
    simp [unitProbe, ne]
  unfold differenceRow pairedDot
  cases side with
  | false =>
    rw [changed, kept true false (by decide)]
    exact dot_flip _ _ _
  | true =>
    rw [changed, kept false true (by decide), dot_comm _ (flipInput _ _), dot_comm _ (fun j => x (slot (j,true)))]
    exact dot_flip _ _ _

theorem pairedDot_rows_injective : Function.Injective (differenceRow (pairedDot slot)) := by
  intro x y rows
  funext k
  obtain ⟨⟨i,s⟩, rfl⟩ := slot.surjective k
  have h := congrFun rows (unitProbe (slot (i,!s)))
  simpa only [pairedDot_probe, Bool.not_not] using h

/-- Binary mixed gates, free transparent gates, arbitrary depth and sharing: at least n mixed gates. -/
theorem pairedDot_mixing_lower_bound (layout : Fin n × Bool ≃ Fin c.inputs)
    (gates : c.IsExact booleanSpecification.perturbValue)
    (binary : ∀ i : c.MixNode, (c.nodes.get i.val).gate.arity ≤ 2)
    (computes : ComputesAt c port (pairedDot layout)) : n ≤ Nat.card c.MixNode := by
  have ports := inputs_le_mixPorts gates computes (pairedDot_rows_injective layout)
  have cap := c.mixPort_card_le 2 binary
  have bits : n * 2 = c.inputs := by simpa using Fintype.card_congr layout
  omega

end DeltaCircuit.BooleanComplexity
