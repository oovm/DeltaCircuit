import DeltaCircuitAlgebraicComplexity.ValiantBalancedPrice

/-! A shared Boolean tag produces two diagonal blocks. Erasing the tag
at each terminal is a local linear map, and yields the ordinary sum
with its original coefficients over any field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal

variable {d : ℕ} {Q R K : Type} [Field K]

def block (b : Bool) (f : Table d Q K) : Table d (Bool × Q) K :=
  fun z => if (fun i => (z i).1) = (fun _ => b) then f (fun i => (z i).2) else 0

def tagged (f g : Table d Q K) := block false f + block true g

variable [Fintype Q]

def LocalImage (f : Table d Q K) (g : Table d R K) : Prop :=
  ∃ L : Port d → Q → R → K, ∀ y,
    g y = ∑ x, f x * ∏ i, L i (x i) (y i)

open scoped Classical in
def forget (K : Type) [Field K] (_ : Port d) (x : Bool × Q) (y : Q) : K :=
  if x.2 = y then 1 else 0

theorem forget_block (b : Bool) (f : Table d Q K) (y : Assignment d Q) :
    (∑ z, block b f z * ∏ i, forget K i (z i) (y i)) = f y := by
  classical
  let z₀ : Assignment d (Bool × Q) := fun i => (b, y i)
  rw [Finset.sum_eq_single z₀]
  · simp [block, z₀, forget]
  · intro z _ ne
    by_cases same : (fun i => (z i).1) = (fun _ => b)
    · have diff : ∃ i, (z i).2 ≠ y i := by
        by_contra! h
        apply ne
        funext i
        exact Prod.ext (congrFun same i) (h i)
      obtain ⟨i, hi⟩ := diff
      have zero : (∏ j, forget K j (z j) (y j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [forget, hi])
      rw [zero, mul_zero]
    · simp [block, same]
  · simp

theorem add_local (f g : Table d Q K) : LocalImage (tagged f g) (f+g) := by
  refine ⟨forget K, fun y => ?_⟩
  simp only [tagged, Pi.add_apply, add_mul, Finset.sum_add_distrib, forget_block]

theorem tagged_ne_zero {f g : Table d Q K} (nz : f+g ≠ 0) : tagged f g ≠ 0 := by
  intro zero
  obtain ⟨L, h⟩ := add_local f g
  apply nz
  funext i
  rw [h, zero]
  simp

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal
