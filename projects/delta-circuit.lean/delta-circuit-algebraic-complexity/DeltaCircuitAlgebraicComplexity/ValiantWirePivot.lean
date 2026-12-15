import DeltaCircuitAlgebraicComplexity.ValiantWirePrivate

/-! A change of basis inside one cut preserves global minimality. The
new private test kills the shifted factors against arbitrary partners. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

def rotateLeft (i : I) (c : I → K) (u : I → Table E K w) (j : I) :=
  if j = i then u i else u j - c j • u i

def rotateRight (i : I) (c : I → K) (v : I → Table E K w) (j : I) :=
  if j = i then v i + ∑ l ∈ univ.erase i, c l • v l else v j

theorem Least.rotate (h : Least m o a u v) (i : I) (c : I → K)
    (support : ∀ j, a j ≠ a i → c j = 0) :
    Least m o a (rotateLeft i c u) (rotateRight i c v) := by
  refine ⟨h.wide,fun z => ?_,h.minimal⟩
  let p := fun j => piece (a j) o (u j) (v j) z
  let d := fun j => c j * piece (a i) o (u i) (v j) z
  let q := fun j => piece (a j) o (rotateLeft i c u j) (rotateRight i c v j) z
  have away (j : I) (hj : j ∈ univ.erase i) : q j = p j - d j := by
    have ne := (mem_erase.mp hj).1
    by_cases same : a j = a i
    · simp [q,p,d,piece,rotateLeft,rotateRight,ne,same,sub_mul,mul_assoc]
    · simp [q,p,d,piece,rotateLeft,rotateRight,ne,support j same]
  have pivot : q i = p i + ∑ j ∈ univ.erase i, d j := by
    simp only [q,p,d,piece,rotateLeft,rotateRight,↓reduceIte,Pi.add_apply,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun j _ => mul_left_comm _ _ _)
  rw [h.total]
  change ∑ j, p j = ∑ j, q j
  rw [← add_sum_erase _ p (mem_univ i),← add_sum_erase _ q (mem_univ i),
    pivot,sum_congr (s₁ := univ.erase i) rfl away,sum_sub_distrib]
  abel

omit [Fintype E] in
theorem rotated_read {i : I} {c : I → K} {s : I → Bool} {φ : Table E K w →ₗ[K] K}
    (t : Private o a (rotateLeft i c u) (rotateRight i c v) i s φ)
    (ci : c i = 1) (j : I) (left : s j = false) (same : a j = a i)
    (f : Table E K w) :
    φ (piece (a i) o (u j) f) = c j * φ (piece (a i) o (u i) f) := by
  by_cases ne : j = i
  · simp [ne,ci]
  have z := t.kill j ne f
  rw [replace,left,if_neg (by decide : ¬ false = true),same,rotateLeft,if_neg ne] at z
  have split : piece (a i) o (u j - c j • u i) f =
      piece (a i) o (u j) f - c j • piece (a i) o (u i) f := by
    funext x
    simp [piece,sub_mul,mul_assoc]
  rw [split,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at z
  exact z

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
