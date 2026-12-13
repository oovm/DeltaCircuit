import DeltaCircuitAlgebraicComplexity.ValiantGridOrderedWitness

/-! A block of wires has one joint row address. Overwrite its chosen ends
and pin the opposite ends to a matching word when cancelling the block. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K A : Type} [Field K] [Fintype A]

def putBlock (b : Finset (Fin d)) (σ : Fin d → Bool) (x : b → A)
    (y : Arena d → A) (p : Arena d) : A :=
  match p with
  | .inl _ => y p
  | .inr (e,r) => if he : e ∈ b then if r = σ e then x ⟨e,he⟩ else y p else y p

def blockView (b : Finset (Fin d)) (σ : Fin d → Bool) (x z : b → A) (y : Arena d → A) :=
  putBlock b σ x (putBlock b (fun e => !(σ e)) z y)

def contractBlock (b : Finset (Fin d)) (σ : Fin d → Bool) (v : (b → A) → K) (z : b → A)
    (f : Tensor (Arena d) A K) : Tensor (Arena d) A K :=
  fun y => ∑ x, v x * f (blockView b σ x z y)

omit [Fintype A] in
theorem block_view_tip (b : Finset (Fin d)) (σ : Fin d → Bool) (x z : b → A)
    (y : Arena d → A) (e : Fin d) (r : Bool) :
    blockView b σ x z y (tipAt e r) =
      if he : e ∈ b then (if r = σ e then x ⟨e,he⟩ else z ⟨e,he⟩) else y (tipAt e r) := by
  cases r <;> cases h : σ e <;> simp [blockView,putBlock,tipAt,h]

open scoped Classical in
omit [Fintype A] in
theorem block_view_eq (K : Type) [Field K] {b s : Finset (Fin d)} (sub : b ⊆ s)
    (σ : Fin d → Bool) (x z : b → A) (y : Arena d → A) :
    wordTarget K A s (blockView b σ x z y) =
      if x = z then wordTarget K A (s \ b) y else 0 := by
  classical
  have eq : (∀ e ∈ s, blockView b σ x z y (tipAt e true) =
      blockView b σ x z y (tipAt e false)) ↔
      x = z ∧ ∀ e ∈ s \ b, y (tipAt e true) = y (tipAt e false) := by
    constructor
    · intro ok
      constructor
      · funext ⟨e,he⟩
        cases h : σ e <;> simpa [block_view_tip,h,he,eq_comm] using ok e (sub he)
      · intro e he
        obtain ⟨es,eb⟩ := Finset.mem_sdiff.mp he
        simpa [block_view_tip,eb] using ok e es
    · rintro ⟨rfl,ok⟩ e he
      by_cases eb : e ∈ b
      · simp [block_view_tip,eb]
      simpa [block_view_tip,eb] using ok e (Finset.mem_sdiff.mpr ⟨he,eb⟩)
  simp only [wordTarget,eq]
  by_cases hz : x = z <;> simp [hz]

theorem contract_target {b s : Finset (Fin d)} (sub : b ⊆ s)
    (σ : Fin d → Bool) (v : (b → A) → K) (z : b → A) (one : v z = 1) :
    contractBlock b σ v z (wordTarget K A s) = wordTarget K A (s \ b) := by
  classical
  funext y
  simp [contractBlock,block_view_eq K sub,mul_ite,one]

theorem contract_sum {I : Type} (b : Finset (Fin d)) (σ : Fin d → Bool)
    (v : (b → A) → K) (z : b → A) (t : Finset I) (f : I → Tensor (Arena d) A K) :
    contractBlock b σ v z (∑ a ∈ t, f a) = ∑ a ∈ t, contractBlock b σ v z (f a) := by
  funext y
  simp only [contractBlock,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
