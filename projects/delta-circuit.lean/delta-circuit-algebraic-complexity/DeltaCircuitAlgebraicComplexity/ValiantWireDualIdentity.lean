import DeltaCircuitAlgebraicComplexity.ValiantWireDualReadout

/-! Retain two free boundary addresses. All off-diagonal cancellations
and all diagonal ones are tested by the same functional on the interior. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset Submodule Matrix
open scoped Classical

variable {K E I X J D : Type} [Field K] [Fintype I] [Fintype X]
  [Fintype J] [Fintype D] {w v L : ℕ}

def Pieces (F : I → X → X → Ends E (Fin w) → K) :=
  span K (Set.range (fun p : I × X × X => F p.1 p.2.1 p.2.2))

def Mark (F : I → X → X → Ends E (Fin w) → K)
    (f : (Ends E (Fin w) → K) →ₗ[K] K) (i : I) : Matrix X X K :=
  Matrix.of fun x y => f (F i x y)

omit [Fintype X] in
theorem mark_sum (F : I → X → X → Ends E (Fin w) → K)
    (eq : ∀ x y, ∑ i, F i x y = if x = y then agree K else 0)
    (f : (Ends E (Fin w) → K) →ₗ[K] K) (norm : f (agree K) = 1) :
    ∑ i, Mark F f i = 1 := by
  ext x y
  simp only [Matrix.sum_apply,Mark,of_apply,← map_sum,eq,Matrix.one_apply]
  split <;> simp [norm]

theorem Probe.target (e : Probe E K v w) : e.run (agree K) = agree K := by
  funext z
  have h := e.exact_sum (fun _ : Unit => agree K) (by simp) z
  simpa using h.symm

/-- Distinct interior tables for all pairs of boundary addresses, with
one readout chosen *before* the boundary coefficients and later probes. -/
theorem marked [Nonempty J] (time : J → ℕ) (b : ℕ)
    (F : I → X → X → Ends (J × D) (Fin w) → K)
    (eq : ∀ x y, ∑ i, F i x y = if x = y then agree K else 0)
    (pos : 0 < v) (grow : 0 < L)
    (small : (Fintype.card (I × X × X) + 1) * b < v ^ Fintype.card D)
    (room : v * L ^ (Fintype.card (I × X × X) + 1) ≤ w) :
    ∃ k < Fintype.card (I × X × X) + 1,
      ∃ e : Probe (J × D) K (v * L ^ (k+1)) w,
      ∃ f : (Ends (J × D) (Fin w) → K) →ₗ[K] K,
        (∑ i, Mark F f i = 1) ∧
        ∀ G ∈ Pieces F, f G ≠ 0 → Survives time (v * L ^ k) b (e.run G) := by
  let A := fun p : I × X × X => F p.1 p.2.1 p.2.2
  obtain ⟨k,hk,e,ψ,norm,high⟩ := readout time b A pos grow small room
  refine ⟨k,hk,e,ψ.comp e.linear,mark_sum F eq _ ?_,high⟩
  change ψ (e.run (agree K)) = 1
  rw [e.target,norm]

theorem mark_rank (F : I → X → X → Ends E (Fin w) → K)
    (f : (Ends E (Fin w) → K) →ₗ[K] K) (eq : ∑ i, Mark F f i = 1) :
    Fintype.card X ≤ ∑ i, (Mark F f i).rank := by
  have sub : Separated (fun x y => ∑ i, Mark F f i x y) (∑ i, (Mark F f i).rank) := by
    apply Chain.Live.separated_batch (F := fun i x y => Mark F f i x y)
    intro i _
    exact factor_rank (fun x y => Mark F f i x y)
  have id : Matrix.of (fun x y => ∑ i, Mark F f i x y) = (1 : Matrix X X K) := by
    rw [← eq]
    ext x y
    rw [of_apply,Matrix.sum_apply]
  have h := sub.rank_le
  rwa [id,Matrix.rank_one] at h

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
