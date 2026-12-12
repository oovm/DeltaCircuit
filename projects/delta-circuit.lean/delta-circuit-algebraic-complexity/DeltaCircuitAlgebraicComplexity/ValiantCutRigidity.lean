import DeltaCircuitAlgebraicComplexity.ValiantCutFourTables

/-! A cut either sees a shared label at every width or at no width.
Test tagged tables at one bit less than the available width, then
recover the price at full width by subtracting the common tag. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
open Terminal

variable {d : ℕ} {K J : Type} [Field K]

def base (K : Type) [Field K] (d w : ℕ) : Table d (Fin (2^w)) K :=
  series K (fun (_ : Unit) (_ : Port d) => 0)

theorem base_ne (K : Type) [Field K] (d w : ℕ) : base K d w ≠ 0 := by
  intro h
  simpa [base, series] using congrFun h (fun _ => 0)

theorem base_one (F : TerminalWeights d K) (hd : 0 < d) (w : ℕ) :
    F.val (base K d w) = 1 := by
  refine le_antisymm ?_ (F.one_le hd _ (base_ne K d w))
  have h := relabel K (fun r : Unit => fun _ : Port d => r)
    (fun _ _ => (0 : Fin (2^w))) (fun _ _ => 0) (fun _ _ => rfl)
  change Restricts (diagonal K d Unit) (base K d w) at h
  rw [diagonal_unit] at h
  exact (F.mono h).trans_eq F.unit

def label (K : Type) [Field K] (w : ℕ) (S : Port d → Prop) : Table d (Fin (2^w)) K :=
  array K (share 0 S)

def Binary (G : TerminalWeights d K) (S : Port d → Prop) : Prop :=
  (∀ k, G.val (label K k S) = 1) ∨ (∀ k, G.val (label K k S) = (2 : ℝ)^k)

theorem binary_weights {L R : Type} [Fintype L] [Fintype R] [Nonempty L] [Nonempty R]
    [DecidableEq L] [DecidableEq R] (e : L ⊕ R ≃ Port d) (K : Type) [Field K]
    {S : Port d → Prop} (hs : ∃ p, S p) : Binary (weights e K) S := by
  classical
  have : Nonempty (Port d) := ⟨hs.choose⟩
  by_cases h : crosses e S
  · right
    intro k
    simp [weights, label, share_rank e K _ hs, h]
  · left
    intro k
    simp [weights, label, share_rank e K _ hs, h]

variable [Fintype J] {F : TerminalWeights d K} {G : J → TerminalWeights d K}
    {c : J → ℝ} {w : ℕ}

theorem Represents.drop_tag (h : Represents F G c (Fin (2^(w+1)))) (hd : 0 < d)
    {f : Table d (Fin (2^w)) K} (hf : f ≠ 0) :
    Real.log (F.val f) = ∑ j, c j * Real.log ((G j).val f) := by
  let e : Bool × Fin (2^w) ≃ Fin (2^(w+1)) :=
    Fintype.equivOfCardEq (by simp [pow_succ, Nat.mul_comm])
  have twice (H : TerminalWeights d K) :
      Real.log (H.val f + H.val f) = Real.log 2 + Real.log (H.val f) := by
    rw [← two_mul, Real.log_mul (by norm_num)
      (zero_lt_one.trans_le (H.one_le hd f hf)).ne']
  have a := h.tag F G c hd e hf f
  have b := h.tag F G c hd e (base_ne K d w) (base K d w)
  simp only [base_one _ hd, one_add_one_eq_two] at b
  simp only [twice, mul_add, Finset.sum_add_distrib] at a
  rw [← b] at a
  exact add_left_cancel a

theorem Represents.rigid (h : Represents F G c (Fin (2^(w+1)))) (hd : 0 < d)
    (hw : 0 < w) {S : Port d → Prop} (hs : ∃ p, S p) (hb : ∀ j, Binary (G j) S) :
    Real.log (F.val (label K (w+1) S)) = 0 ∨
      Real.log (F.val (label K (w+1) S)) = ((w+1 : ℕ) : ℝ) * Real.log 2 := by
  have : Nonempty (Port d) := ⟨hs.choose⟩
  have nz (k : ℕ) : label K k S ≠ 0 := share_ne K _ hs
  let e : Bool × Fin (2^w) ≃ Fin (2^(w+1)) :=
    Fintype.equivOfCardEq (by simp [pow_succ, Nat.mul_comm])
  have dich := h.four_tables F G c hd e (label K w S) (base K d w)
    (diagonal K d (Fin (2^w))) (nz w) (base_ne K d w) (by positivity : (0:ℝ) < 2^w)
    (base_one F hd w) (F.bits w) (fun j => base_one (G j) hd w) (fun j => (G j).bits w)
    (fun j => (hb j).imp (fun a => a w) (fun a => a w))
  have ratio : (w : ℝ) * Real.log (F.val (label K (w+1) S)) =
      ((w+1 : ℕ) : ℝ) * Real.log (F.val (label K w S)) := by
    rw [h _ (nz _), h.drop_tag hd (nz _), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hb j with lo | hi
    · simp [lo]
    · rw [hi, hi, Real.log_pow, Real.log_pow]
      ring
  have wn : (w : ℝ) ≠ 0 := by positivity
  rcases dich with lo | hi
  · left
    apply mul_left_cancel₀ wn
    simpa [lo] using ratio
  · right
    apply mul_left_cancel₀ wn
    rw [ratio, hi, Real.log_pow]
    ring

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
