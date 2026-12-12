import DeltaCircuitAlgebraicComplexity.ValiantGridPositiveShift

/-! A single nonnegative layout is enough to force a price strictly
between zero and that of a full broadcast. This needs no sum law. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Terminal Placement Blocks
variable {d : ℕ} {K : Type} [Field K] [Nonempty (Port d)]

def terminal (P : Cost (Arena d) K) : Cost (Port d) K :=
  Idle.cost (Equiv.sumComm (Port d) (Slot d)) P

theorem terminal_val (P : Cost (Arena d) K) {A : Type} [Fintype A] (a : A) (f : Table d A K) :
    (terminal P).val f = P.val (fixed a f) := by
  rw [terminal, Idle.pin_price _ _ a]
  apply congrArg P.val
  funext y
  by_cases h : ∀ i : Slot d, y (.inl i) = a
  · simp [Idle.pin, fixed, h]
    rfl
  · simp only [Idle.pin, fixed, Equiv.sumComm_apply, Sum.swap_inr,
      h, ↓reduceIte]

theorem pair_rate (P : Cost (Arena d) K) (g : Grid d) (p q : Port d) :
    rate (terminal P) (ends p q) = (atGrid P g).distance false (.inr p) (.inr q) := by
  have h := common P g 0 (Cut.label K 1 (ends p q))
  rw [pad_ends, ← terminal_val] at h
  have l := (atGrid P g).wire_bits (0 : Fin (2^1)) (.inr p) (.inr q)
  have r := (terminal P).share_bits (S := ends p q) ⟨p,Or.inl rfl⟩ 1 0
  rw [Nat.cast_one, one_mul] at l r
  exact r.symm.trans (h.symm.trans l)

variable {P : Cost (Arena d) K}

theorem Tests.short (t : Tests P) (hd : 3 ≤ d) (i j : Fin d) (ne : i ≠ j) (b : Bool) :
    rate (terminal P) (ends (i,b) (j,true)) < 2 := by
  let g := shift hd j
  let R := atGrid P g
  let p : Port d := (i,b)
  let q : Port d := (j,true)
  have free : R.val (array K (hub d false)) ≤ 0 := by
    have fits : ∀ k ∈ (Loop.trunk d).slots, k ≤ d := by simp [trunk_slots]
    have le := t.diagonal g (Loop.trunk d) fits
    rw [shift_width hd j _ fits, mul_zero] at le
    exact (shared P g false _).le.trans le
  have mid := (R.via_hub false (endpoint p) (endpoint q)).trans free
  have link (k : Port d) : R.distance false (.inl (endpoint k)) (.inr k) ≤
      lengthAt d (read g) (stepSize d) k := (shared P g false _).le.trans (t.link g k)
  rw [pair_rate P g]
  refine lt_of_le_of_lt ((R.triangle false _ (.inl (endpoint p)) _).trans
    (add_le_add ((R.symm _ _ _).le.trans (link p)) ?_)) (shift_short hd i j ne b)
  exact (R.triangle _ _ (.inl (endpoint q)) _).trans
    ((add_le_add mid (link q)).trans_eq (zero_add _))

theorem Tests.opposite (t : Tests P) (i : Fin d) :
    2 ≤ rate (terminal P) (ends (i,false) (i,true)) := by
  rw [pair_rate P 0]
  exact (t.edge i).trans_eq (shared P 0 false _).symm

theorem Tests.intermediate (t : Tests P) (hd : 3 ≤ d) :
    ∃ p q : Port d, p.1 ≠ q.1 ∧ 1 ≤ rate (terminal P) (ends p q) ∧
      rate (terminal P) (ends p q) < 2 := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have ne : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  let R := atGrid P 0
  have h := R.triangle false (.inr (i,false)) (.inr (j,true)) (.inr (i,true))
  rw [R.symm false (.inr (j,true)) (.inr (i,true))] at h
  change (atGrid P 0).distance _ _ _ ≤
    (atGrid P 0).distance _ _ _ + (atGrid P 0).distance _ _ _ at h
  rw [← pair_rate, ← pair_rate, ← pair_rate] at h
  have total := (t.opposite i).trans h
  by_cases le : 1 ≤ rate (terminal P) (ends (i,false) (j,true))
  · exact ⟨(i,false),(j,true),ne,le,t.short hd i j ne false⟩
  · exact ⟨(i,true),(j,true),ne,by linarith only [total,le],t.short hd i j ne true⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
