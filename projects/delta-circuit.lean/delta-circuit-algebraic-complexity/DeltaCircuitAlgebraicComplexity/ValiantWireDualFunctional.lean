import DeltaCircuitAlgebraicComplexity.ValiantWireDualSpan

/-! A common normalized linear functional on all recombinations of the
same original subtotals, chosen before any further legal compression. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset Submodule
open scoped Classical

variable {K I J D : Type} [Field K] [Fintype I] [Fintype J] [Fintype D]
  {v w L n b : ℕ} {time : J → ℕ}

structure Detects (time : J → ℕ) (n b : ℕ)
    (F : I → Ends (J × D) (Fin w) → K) (φ : (I → K) →ₗ[K] K) : Prop where
  normalized : φ 1 = 1
  high : ∀ c, φ c ≠ 0 → Survives time n b (mix F c)

theorem functional (time : J → ℕ) (b : ℕ) (F : I → Ends (J × D) (Fin w) → K)
    (eq : ∀ z, agree K z = ∑ i, F i z) (pos : 0 < v) (grow : 0 < L)
    (small : Fintype.card I * b < v ^ Fintype.card D)
    (room : v * L ^ Fintype.card I ≤ w) :
    ∃ k < Fintype.card I, ∃ e : Probe (J × D) K (v * L ^ (k+1)) w,
      ∃ φ : (I → K) →ₗ[K] K, Detects time (v * L ^ k) b (fun i => e.run (F i)) φ := by
  let S := fun n (e : Probe (J × D) K n w) =>
    span K (Low time b (fun i => e.run (F i)))
  have down (n m : ℕ) (e : Probe (J × D) K n w) (g : Probe (J × D) K m n) :
      S n e ≤ S m (.seq e g) := span_down time b (fun i => e.run (F i)) g
  have avoid (n : ℕ) (e : Probe (J × D) K n w) (hn : v ≤ n) : (1 : I → K) ∉ S n e :=
    outside time b _ (e.exact_sum F eq) (pos.trans_le hn)
      (small.trans_le (Nat.pow_le_pow_left hn _))
  have proper (e : Probe (J × D) K v w) : S v e ≠ ⊤ := by
    intro h
    exact avoid v e le_rfl (by rw [h]; exact mem_top)
  obtain ⟨k,hk,e,locked⟩ := plateau S down proper room
  obtain ⟨ψ,ne,ker⟩ := exists_le_ker_of_notMem
    (avoid _ e (Nat.le_mul_of_pos_right _ (pow_pos grow _)))
  refine ⟨k,hk,e,(ψ 1)⁻¹ • ψ,inv_mul_cancel₀ ne,?_⟩
  intro c nonzero g r j s B legal
  apply lt_of_not_ge
  intro le
  have mem : c ∈ S _ e := by
    rw [← locked g]
    apply subset_span
    refine ⟨r,j,s,B,legal,?_⟩
    rw [g.mix_run] at le
    exact le
  have z := LinearMap.mem_ker.mp (ker mem)
  exact nonzero (by simp [z])

/-- Each direction with nonzero weight survives arbitrary perturbations
from the common kernel. The perturbation may depend on the next probe. -/
theorem Detects.coset {F : I → Ends (J × D) (Fin w) → K} {φ : (I → K) →ₗ[K] K}
    (h : Detects time n b F φ) {c d : I → K} (live : φ c ≠ 0) (dead : φ d = 0) :
    Survives time n b (mix F c + mix F d) := by
  rw [← map_add]
  exact h.high _ (by simpa [dead] using live)

theorem Detects.pivot {F : I → Ends (J × D) (Fin w) → K} {φ : (I → K) →ₗ[K] K}
    (h : Detects time n b F φ) :
    ∃ i, ∀ d, φ d = 0 → Survives time n b (F i + mix F d) := by
  have some : ∃ i : I, φ (Pi.single i 1) ≠ 0 := by
    by_contra! zero
    have all : (∑ i : I, Pi.single i (1 : K)) = (1 : I → K) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    have norm := h.normalized
    rw [← all,map_sum] at norm
    simp [zero] at norm
  obtain ⟨i,hi⟩ := some
  refine ⟨i,fun d hd => ?_⟩
  have unit : mix F (Pi.single i 1) = F i := by
    simp [mix,Pi.single_apply,ite_smul]
  rw [← unit]
  exact h.coset hi hd

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
