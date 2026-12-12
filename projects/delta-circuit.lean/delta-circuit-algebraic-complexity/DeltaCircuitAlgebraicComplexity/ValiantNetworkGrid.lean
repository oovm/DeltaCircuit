import DeltaCircuitAlgebraicComplexity.ValiantNetworkBitPacking

/-! The proof uses d+1 slots in d coordinates. Each coordinate is at
most floor(d/3) at the chosen scales. Truncating every other index
preserves all the geometric tests, including the Gaussian integral. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Mixed Terminal Placement Placement.Directions

abbrev Grid (d : ℕ) := Fin (d+1) → Fin d → Fin (d/3+1)

namespace Grid
variable {d n : ℕ}

def read (g : Grid d) (i e : ℕ) : ℤ :=
  if hi : i ≤ d then
    if he : e < d then (g ⟨i, Nat.lt_succ_of_le hi⟩ ⟨e, he⟩).val else 0
  else 0

theorem coordinate_bound (t : Profile ℕ) (fits : 4^n ≤ d+1) (i : ℕ) (e : Fin d) :
    (site t n i e.val).toNat ≤ d/3 := by
  have h := site_mass t n i d
  have le := Finset.single_le_sum (f := site t n i)
    (fun j _ => site_nonneg t n i j) (Finset.mem_range.mpr e.isLt)
  have hn : (4:ℤ)^n ≤ (d:ℤ)+1 := by exact_mod_cast fits
  omega

def encode (t : Profile ℕ) (fits : 4^n ≤ d+1) : Grid d :=
  fun i e => ⟨(site t n i e.val).toNat, Nat.lt_succ_of_le (coordinate_bound t fits i e)⟩

theorem read_encode (t : Profile ℕ) (fits : 4^n ≤ d+1) {i e : ℕ}
    (hi : i ≤ d) (he : e < d) :
    read (encode t fits) i e = site t n i e := by
  simp [read, encode, hi, he, Int.toNat_of_nonneg (site_nonneg t n i e)]

theorem length_encode (t : Profile ℕ) (fits : 4^n ≤ d+1) (u : ℝ) (p : Port d) :
    lengthAt d (read (encode t fits)) u p = lengthAt d (site t n) u p := by
  have eq (i e : ℕ) (hi : i ≤ d) (s : ℝ) :
      leg d (read (encode t fits) i) e s u = leg d (site t n i) e s u := by
    unfold leg
    apply congrArg Real.sqrt
    exact Finset.sum_congr rfl fun j hj => by rw [read_encode t fits hi (Finset.mem_range.mp hj)]
  rcases p with ⟨e,b⟩
  cases b
  · exact eq e e e.isLt.le _
  · exact eq (e.val+1) e e.isLt _

theorem width_encode (t : Profile ℕ) (fits : 4^n ≤ d+1) (s : Profile ℕ)
    (ok : ∀ i ∈ s.slots, i ≤ d) :
    width d (read (encode t fits)) s = width d (site t n) s := by
  have eq : peak d (read (encode t fits)) s = peak d (site t n) s := by
    funext x
    apply Finset.sup'_congr _ rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [read_encode t fits (ok i (List.mem_toFinset.mp hi)) (Finset.mem_range.mp hj)]
  rw [width, width, eq]

theorem calibrate {K : Type} [Field K] {P : Cost (Site d) K} {w : ℕ} {u : ℝ}
    (t : Profile ℕ) (fits : 4^n ≤ d+1)
    (h : Calibration P w (read (encode t fits)) u) : Calibration P w (site t n) u where
  diagonal j s ok := by rw [← width_encode t fits s ok]; exact h.diagonal j s ok
  link a p := by rw [← length_encode t fits u p]; exact h.link a p

end Grid
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
