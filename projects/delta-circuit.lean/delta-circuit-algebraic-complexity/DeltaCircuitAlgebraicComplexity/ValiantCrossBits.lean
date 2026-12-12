import DeltaCircuitAlgebraicComplexity.ValiantSeparated
import DeltaCircuitAlgebraicComplexity.ValiantLocalExpansion

/-! Across a fixed cut, a monochromatic subtree can perform its entire
contraction on one side. Only labels above both colours need sharing. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Mixed.Profile

variable {I σ K X Y : Type} [Field K]

def Local (c : I → Bool) (e : X → Y → I → σ) : Prop :=
  ∀ i, (c i = false → ∀ x y z, e x y i = e x z i) ∧
    (c i = true → ∀ x y z, e x y i = e z y i)

def Mono (c : I → Bool) (s : Profile I) : Prop :=
  ∃ b, ∀ i ∈ s.slots, c i = b

open scoped Classical in
def crossBits (c : I → Bool) : Profile I → ℕ
  | .tip _ => 0
  | .node j a b =>
    if Mono c (.node j a b) then 0 else j + (crossBits c a + crossBits c b)

theorem contract_congr (s : Profile I) (f : Decoder σ K s) (x y : I → σ)
    (h : ∀ i ∈ s.slots, x i = y i) : contract x s f = contract y s f := by
  induction s with
  | tip i => exact congrArg f (h i (by simp [slots]))
  | node j a b il ir =>
    rw [contract, contract]
    apply Finset.sum_congr rfl
    intro r _
    exact congrArg₂ (· * ·) (il _ fun i hi => h i (by simp [slots, hi]))
      (ir _ fun i hi => h i (by simp [slots, hi]))

variable {c : I → Bool} {e : X → Y → I → σ}

theorem mono_separated (he : Local c e) (x₀ : X) (y₀ : Y) (s : Profile I)
    (f : Decoder σ K s) (h : Mono c s) :
    Separated (fun x y => contract (e x y) s f) 1 := by
  obtain ⟨b, hb⟩ := h
  cases b with
  | false =>
    have eq (x : X) (y : Y) : contract (e x y) s f = contract (e x y₀) s f * 1 := by
      rw [mul_one]
      exact contract_congr _ _ _ _ fun i hi => (he i).1 (hb i hi) _ _ _
    exact (funext (fun x => funext (eq x))).symm ▸
      Separated.single (fun x => contract (e x y₀) s f) (fun _ : Y => 1)
  | true =>
    have eq (x : X) (y : Y) : contract (e x y) s f = 1 * contract (e x₀ y) s f := by
      rw [one_mul]
      exact contract_congr _ _ _ _ fun i hi => (he i).2 (hb i hi) _ _ _
    exact (funext (fun x => funext (eq x))).symm ▸
      Separated.single (fun _ : X => 1) (fun y => contract (e x₀ y) s f)

theorem cross_separated (he : Local c e) (x₀ : X) (y₀ : Y) (s : Profile I)
    (f : Decoder σ K s) :
    Separated (fun x y => contract (e x y) s f) (2 ^ crossBits c s) := by
  classical
  induction s with
  | tip i =>
    rw [crossBits, pow_zero]
    exact mono_separated he x₀ y₀ _ _ ⟨c i, by simp [slots]⟩
  | node j a b il ir =>
    rw [crossBits]
    split
    · rename_i h
      rw [pow_zero]
      exact mono_separated he x₀ y₀ _ _ h
    · rw [pow_add, pow_add, ← Fintype.card_fin (2^j)]
      simp only [contract]
      exact Separated.sum (F := fun r : Fin (2^j) => fun x y =>
        contract (e x y) a (f r).1 * contract (e x y) b (f r).2)
        (fun r => (il (f r).1).mul (ir (f r).2))

end DeltaCircuit.AlgebraicComplexity.Valiant.Mixed.Profile
