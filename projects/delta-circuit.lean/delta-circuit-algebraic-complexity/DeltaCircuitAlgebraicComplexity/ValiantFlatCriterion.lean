import DeltaCircuitAlgebraicComplexity.ValiantFlatStock

/-! Move all additions to the outside. Different summands may use
different layouts, products and local matrices; the cost is unchanged. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Pricing

variable {d : ℕ} {K A B : Type} [Field K] [Fintype A] [Fintype B]
  {c r k : ℝ} {x : Tensor (Arena d) A K} {z : Format (Arena d) K}

theorem Flat.decode (h : Flat d K c A x r) (L : Arena d → A → B → K) :
    Flat d K c B (action x L) r := by
  induction h with
  | zero => rw [action_zero]; exact .zero
  | @term v p a s f =>
    let := v.finite
    change Restricts v.data a at f
    exact .term s (f.then_map ⟨L,rfl⟩)
  | plus _ _ i j => rw [action_add]; exact .plus i j

theorem Flat.adjoin (h : Flat d K c A x r) (b : Supply d K c z k) :
    (letI := z.finite; Flat d K c (A × z.alphabet) (tensor x z.data) (k*r)) := by
  let := z.finite
  induction h with
  | zero =>
    have eq : tensor (0 : Tensor (Arena d) A K) z.data = 0 := by
      funext y
      simp [tensor]
    rw [eq,mul_zero]
    exact .zero
  | @term v p a s f =>
    let := v.finite
    change Restricts v.data a at f
    exact .term (.push s b) (f.right z.data)
  | @plus a a' _ _ _ _ i j =>
    have eq : tensor (a+a') z.data = tensor a z.data + tensor a' z.data := by
      funext y
      simp [tensor,add_mul]
    rw [eq,mul_add]
    exact .plus i j

def Expanded (c : ℝ) (u : Format (Arena d) K) (r : ℝ) : Prop :=
  @Flat d K _ c u.alphabet u.finite u.data r

theorem Forward.expand (h : Forward d K c z r) : Expanded c z r := by
  induction h with
  | leaf h => exact Flat.leaf h
  | @map a b _ _ f i =>
    let := a.finite
    let := b.finite
    change Restricts a.data b.data at f
    obtain ⟨L,hL⟩ := f
    change Flat d K c b.alphabet b.data _
    rw [← hL]
    exact Flat.decode (A := a.alphabet) i L
  | @buy a b _ _ _ h i =>
    let := a.finite
    exact Flat.adjoin (A := a.alphabet) i h
  | @sum D _ a b _ _ _ _ i j => exact Flat.plus (A := D) (x := a) (y := b) i j

theorem expanded_iff_forward : Expanded c z r ↔ Forward d K c z r := by
  let := z.finite
  exact ⟨fun h => Flat.forward (A := z.alphabet) h, Forward.expand⟩

def FlatBound (d : ℕ) (K : Type) [Field K] (c : ℝ) : Prop :=
  ∀ ⦃u p r⦄, Targets d K c u p → Expanded c u r → p ≤ r

theorem flat_iff_forward : FlatBound d K c ↔ ForwardBound d K c :=
  ⟨fun h _ _ _ a b => h a b.expand, fun h _ _ _ a b => h a (expanded_iff_forward.mp b)⟩

theorem flat_iff_safe (hc : 0 < c) :
    FlatBound d K c ↔ Safe (rules d K c) (oneBox (Arena d) K) :=
  flat_iff_forward.trans (forward_iff_safe hc)

theorem separation_of_flat (h : ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧
    ∃ c : ℝ, 0 < c ∧ FlatBound d K c) : VF K ⊂ VBP K := by
  apply separation_of_forward
  intro N
  obtain ⟨d,hd,c,hc,b⟩ := h N
  exact ⟨d,hd,c,hc,flat_iff_forward.mp b⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
