import DeltaCircuitAlgebraicComplexity.ValiantWireDualBoundary
import DeltaCircuitAlgebraicComplexity.ValiantRankSplit

/-! Charge only directions that can survive all further tests. Each
group has its own boundary dictionary; even the column can be adaptive. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset Matrix
open scoped Classical

variable {K I X J D : Type} [Field K] [Fintype I] [Fintype X]
  [Fintype J] [Fintype D] {v w L b : ℕ}

/-- A direction is charged to a group only if it passes every subsequent
probe and every scheduled read at some common scale. -/
def Exposed (time : J → ℕ) (N v L b : ℕ)
    (G : X → X → Ends (J × D) (Fin w) → K) (u : X → K) : Prop :=
  ∃ y, u y = 1 ∧ ∃ k < N, ∃ e : Probe (J × D) K (v * L ^ (k+1)) w,
    Survives time (v * L ^ k) b (e.run (∑ x, u x • G x y))

theorem boundary_charge (time : J → ℕ)
    (F : I → X → X → Ends (J × D) (Fin w) → K)
    (eq : ∀ x y, ∑ i, F i x y = if x = y then agree K else 0)
    (pos : 0 < v) (grow : 0 < L) (small : Fintype.card I * b < v ^ Fintype.card D)
    (room : v * L ^ Fintype.card I ≤ w)
    (T : I → Type) [∀ i, Fintype (T i)] (A : ∀ i, Matrix (T i) X K)
    (cover : ∀ i u, Exposed time (Fintype.card I) v L b (F i) u → A i *ᵥ u ≠ 0) :
    Fintype.card X ≤ ∑ i, Fintype.card (T i) := by
  by_contra! few
  let M : Matrix (Σ i, T i) X K := Matrix.of fun p => A p.1 p.2
  obtain ⟨u,ker,y,hy,k,hk,e,φ,h⟩ := escaping time b F eq pos grow small room M
    (by rwa [Fintype.card_sigma])
  obtain ⟨i,pivot⟩ := h.pivot
  have high := pivot 0 (map_zero _)
  rw [map_zero,add_zero] at high
  refine cover i u ⟨y,hy,k,hk,e,high⟩ ?_
  exact funext fun t => congrFun ker ⟨i,t⟩

/-- It suffices to pay for the actual ranks; the feature sets may be
redundant, and different groups may reuse the same boundary observations. -/
theorem boundary_rank (time : J → ℕ)
    (F : I → X → X → Ends (J × D) (Fin w) → K)
    (eq : ∀ x y, ∑ i, F i x y = if x = y then agree K else 0)
    (pos : 0 < v) (grow : 0 < L) (small : Fintype.card I * b < v ^ Fintype.card D)
    (room : v * L ^ Fintype.card I ≤ w)
    (T : I → Type) [∀ i, Fintype (T i)] (A : ∀ i, Matrix (T i) X K)
    (cover : ∀ i u, Exposed time (Fintype.card I) v L b (F i) u → A i *ᵥ u ≠ 0) :
    Fintype.card X ≤ ∑ i, (A i).rank := by
  have factor (i : I) : ∃ B : Matrix (Fin (A i).rank) X K,
      ∀ u, B *ᵥ u = 0 → A i *ᵥ u = 0 := by
    obtain ⟨U,V,L',R,eq',_,_⟩ := Chain.Network.split_rank (A i)
    refine ⟨V,fun u z => ?_⟩
    calc
      A i *ᵥ u = (U * V) *ᵥ u := by rw [eq']
      _ = 0 := by rw [← Matrix.mulVec_mulVec,z,Matrix.mulVec_zero]
  choose B ker using factor
  have h := boundary_charge time F eq pos grow small room (fun i => Fin (A i).rank) B
    (fun i u high zero => cover i u high (ker i u zero))
  simpa only [Fintype.card_fin] using h

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
