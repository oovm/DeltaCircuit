import DeltaCircuitAlgebraicComplexity.ValiantWireResidualRank
import DeltaCircuitAlgebraicComplexity.ValiantWireDualJointScale

/-! Keep the minimum before any compression. The tested groups are
the images of those exact products, not a new minimum on a smaller alphabet. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I J D : Type} [Field K] [Fintype E] [Fintype I] [Fintype J] [Fintype D]
  {m w b v L t : ℕ} {o : Input E w} {a : I → Ends E Bool} {u f : I → Table E K w}

def subtotal (m : ℕ) (o : Input E w) (a : I → Ends E Bool) (u f : I → Table E K w)
    (c : WideType E m) : Table E K w :=
  ∑ i ∈ univ.filter (fun i => a i = c.val), piece (a i) o (u i) (f i)

theorem Least.total_grouped (h : Least m o a u f) (z : Input E w) :
    agree K z = ∑ c : WideType E m, subtotal m o a u f c z := by
  let g : I → WideType E m := fun i => ⟨a i,h.wide i⟩
  rw [h.total,← sum_fiberwise univ g (fun i => piece (a i) o (u i) (f i) z)]
  refine sum_congr rfl fun c _ => ?_
  have eq : (univ.filter fun i => g i = c) = univ.filter fun i => a i = c.val := by
    ext i
    simp only [mem_filter,Subtype.ext_iff,g]
  rw [eq,subtotal,Finset.sum_apply]

theorem Least.exact_group (h : Least m o a u f) (c : WideType E m) :
    cutRank c.val (subtotal m o a u f c) = multiplicity a c.val := by
  let S := univ.filter fun i => a i = c.val
  let F := fun i => piece (a i) o (u i) (f i)
  let G := ∑ j ∈ univ \ S, F j
  have mem : G ∈ space o a u f S := ⟨f,rfl⟩
  have eq : agree K - G = ∑ i ∈ S, F i := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm,sum_sdiff (subset_univ S)]
    funext z
    rw [Finset.sum_apply]
    exact h.total z
  have low := h.residual S (fun _ => false) mem c.val c.property
  rw [eq] at low
  have count : multiplicity a c.val = S.card := by
    unfold multiplicity
    apply congrArg Finset.card
    ext i
    simp [S]
  rw [count]
  refine le_antisymm ?_ low
  apply cutRank_le
  have one (i) (hi : i ∈ S) : Separated (fun x y => F i (splice c.val x y)) 1 := by
    have same : a i = c.val := (mem_filter.mp hi).2
    simp only [F,piece,same,splice_left,splice_right]
    exact Separated.single _ _
  change Separated (fun x y => (∑ i ∈ S, F i) (splice c.val x y)) S.card
  simpa only [Finset.sum_apply,sum_const,smul_eq_mul,mul_one] using
    Chain.Live.separated_batch (F := fun i x y => F i (splice c.val x y)) (r := fun _ => 1) S one

/-- Apply the common functional to this very minimum. No optimality of
the images on smaller alphabets is assumed. The index set may be any
fixed grouping of the original factors, in particular the wide cuts. -/
theorem Least.tested {H : Type} [Fintype H] {x : Input (J × D) w}
    {c : I → Ends (J × D) Bool} {U V : I → Table (J × D) K w}
    (h : Least m x c U V) (g : I → H) (time : J → ℕ)
    (pos : 0 < v) (grow : 0 < L)
    (small : Fintype.card H * t < v ^ Fintype.card D)
    (room : v * L ^ Fintype.card H ≤ w) :
    let G := fun j z => ∑ i ∈ univ.filter (fun i => g i = j), piece (c i) x (U i) (V i) z
    ∃ k < Fintype.card H, ∃ e : Dual.Probe (J × D) K (v * L ^ (k+1)) w,
      ∃ φ : (H → K) →ₗ[K] K, Dual.Detects time (v * L ^ k) t (fun j => e.run (G j)) φ := by
  intro G
  have eq (z) : agree K z = ∑ j, G j z := by
    rw [h.total]
    exact (sum_fiberwise univ g (fun i => piece (c i) x (U i) (V i) z)).symm
  exact Dual.functional time t G eq pos grow small room

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
