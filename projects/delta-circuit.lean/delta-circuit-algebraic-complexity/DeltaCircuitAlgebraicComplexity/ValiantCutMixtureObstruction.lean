import DeltaCircuitAlgebraicComplexity.ValiantNetworkTranslate

/-! A compatible terminal score needs a genuinely intermediate price.
A pair on another axis supplies the two sides of a triangle with an
opposite pair. Only the terminal prices, not the displaced costs, are
tested for a representation by a linear combination of log ranks. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Terminal Placement
variable {d w : ℕ} {K : Type} [Field K]

def ends (p q : Port d) : Port d → Prop := fun i => i = p ∨ i = q

theorem pad_ends (K : Type) [Field K] (w : ℕ) (p q : Port d) :
    pad 0 (Cut.label K w (ends p q)) =
      array K (wire (0 : Fin (2^w)) (.inr p) (.inr q)) := by
  classical
  funext y
  let a : Fin (2^w) := 0
  have eq (r : Fin (2^w)) : wire a (.inr p) (.inr q) r = y ↔
      (∀ i, y (.inl i) = a) ∧ share a (ends p q) r = fun i => y (.inr i) := by
    constructor
    · rintro rfl
      constructor
      · intro i; simp [wire, share]
      · funext i
        by_cases h : i = p ∨ i = q <;> simp [wire, share, ends, h]
    · rintro ⟨h, t⟩
      funext i
      cases i with
      | inl i => simp [wire, share, h]
      | inr i =>
        by_cases hi : i = p ∨ i = q <;> simpa [wire, share, ends, hi] using congrFun t i
  change pad a (array K (share a (ends p q))) y = array K (wire a (.inr p) (.inr q)) y
  unfold pad array
  by_cases h : ∀ i, y (.inl i) = a
  · rw [ite_eq_left h]
    exact Finset.sum_congr rfl fun r _ => by simp [eq r, h]
  · rw [ite_eq_right h]
    exact (Finset.sum_eq_zero fun r _ => by simp [eq r, h]).symm

namespace Compatible
variable (C : Compatible K d w)

def price (p q : Port d) :=
  C.scale * Real.log (C.weights.val (Cut.label K w (ends p q)))

theorem at_pair (z : ℕ → ℕ → ℤ) (p q : Port d) :
    (C.cost z).distance (0 : Fin (2^w)) (.inr p) (.inr q) = C.price p q := by
  have nz : Cut.label K w (ends p q) ≠ 0 := Cut.share_ne K _ ⟨p, Or.inl rfl⟩
  rw [Cost.distance, ← pad_ends, C.common z 0 _ nz]
  rfl

theorem cross_lt (hw : 0 < w) {p q : Port d} (diff : p.1 ≠ q.1) :
    C.price p q < 2 * w := by
  obtain ⟨v, hp, hq⟩ := short_pair p q diff
  rw [← C.at_pair (fun _ => v)]
  refine ((C.calibrated _).translated p q).trans_lt ?_
  have pos : 0 < (w : ℝ) := by positivity
  linarith only [mul_lt_mul_of_pos_left hp pos, mul_lt_mul_of_pos_left hq pos]

theorem intermediate (hd : 2 ≤ d) (hw : 0 < w) :
    ∃ p q : Port d, p.1 ≠ q.1 ∧ (w : ℝ) ≤ C.price p q ∧ C.price p q < 2 * w := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  let p : Port d := (i,false)
  let q : Port d := (j,false)
  let r : Port d := (i,true)
  have diff : p.1 ≠ q.1 := by intro e; have := congrArg Fin.val e; simp [p,q,i,j] at this
  have t := (C.cost 0).triangle (0 : Fin (2^w)) (.inr p) (.inr q) (.inr r)
  rw [C.at_pair 0 p q, C.at_pair 0 q r] at t
  have h : (C.cost 0).distance (0 : Fin (2^w)) (.inr p) (.inr r) = 2 * w := C.edge i
  rw [h] at t
  by_cases le : (w : ℝ) ≤ C.price p q
  · exact ⟨p,q,diff,le,C.cross_lt hw diff⟩
  · exact ⟨q,r,Ne.symm diff,by linarith only [t,le],C.cross_lt hw (Ne.symm diff)⟩

variable {J : Type} [Fintype J]

theorem no_binary_mixture (hd : 2 ≤ d) (hw : 2 ≤ w)
    (G : J → TerminalWeights d K) (c : J → ℝ)
    (hb : ∀ j p q, Cut.Binary (G j) (ends p q)) :
    ¬ Cut.Represents C.weights G c (Fin (2^w)) := by
  cases w with
  | zero => omega
  | succ n =>
    intro rep
    obtain ⟨p,q,_,lo,hi⟩ := C.intermediate hd (by omega)
    unfold price at lo hi
    have disj := rep.rigid (by omega) (by omega) (S := ends p q) ⟨p,Or.inl rfl⟩
      (fun j => hb j p q)
    rcases disj with z | full
    · rw [z, mul_zero] at lo
      exact (Nat.cast_pos.mpr (by omega : 0 < n+1)).not_ge lo
    · rw [full, mul_left_comm] at hi
      have bound := (C.interval (by omega) (by omega)).1
      apply hi.not_ge
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)

theorem no_cut_mixture (hd : 2 ≤ d) (hw : 2 ≤ w)
    {L R : J → Type} [∀ j, Fintype (L j)] [∀ j, Fintype (R j)]
    [∀ j, DecidableEq (L j)] [∀ j, DecidableEq (R j)]
    [∀ j, Nonempty (L j)] [∀ j, Nonempty (R j)]
    (e : ∀ j, L j ⊕ R j ≃ Port d) (c : J → ℝ) :
    ¬ ∀ f : Table d (Fin (2^w)) K, f ≠ 0 →
      (C.cost 0).val (pad 0 f) = ∑ j, c j * Real.log (Cut.value (e j) f) := by
  intro h
  apply C.no_binary_mixture hd hw (fun j => Cut.weights (e j) K)
    (fun j => C.scale⁻¹ * c j) (fun j p q => Cut.binary_weights (e j) K ⟨p,Or.inl rfl⟩)
  intro f hf
  have eq := h f hf
  rw [C.common 0 0 f hf] at eq
  have nz := (C.positive (by omega) (by omega)).ne'
  simpa only [Cut.weights, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ nz, one_mul] using
    congrArg (C.scale⁻¹ * ·) eq

end Compatible
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
