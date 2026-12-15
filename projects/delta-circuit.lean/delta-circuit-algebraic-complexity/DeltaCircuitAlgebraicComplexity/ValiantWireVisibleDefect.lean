import DeltaCircuitAlgebraicComplexity.ValiantWireShear

/-! Measure only visible first-end defects. The map forgets all values
of the right factor that are never read on the specified cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

namespace Shear

def defect (c : Ends E Bool) (o : Input E w) (e : E) (p : Fin w) (b : Fin w → K) :
    Table E K w →ₗ[K] Table E K w where
  toFun V z := V (splice c o z) - b (z.1 e) * V (splice c o (edit false e z p))
  map_add' V W := by funext z; simp [mul_add]; abel
  map_smul' t V := by funext z; simp [mul_sub,mul_left_comm]

theorem aligned {c : Ends E Bool} {e : E} {p : Fin w} {b : Fin w → K}
    (back : e ∈ backwards c) (U V : Table E K w)
    (zero : defect c o e p b V = 0) :
    Motion.along e b (piece c o U V) := by
  obtain ⟨l,_⟩ := (mem_filter.mp back).2
  intro z
  refine ⟨U (splice c z o) * V (splice c o (edit false e z p)),fun t => ?_⟩
  have fixed : splice c (edit false e z t) o = splice c z o := by
    apply Prod.ext <;> funext j <;> by_cases h : j = e <;> simp [edit,splice,h,l]
  have eq := congrFun zero (edit false e z t)
  change V (splice c o (edit false e z t)) - b ((edit false e z t).1 e) *
    V (splice c o (edit false e (edit false e z t) p)) = 0 at eq
  rw [sub_eq_zero,show (edit false e z t).1 e = t by simp [edit],
    show edit false e (edit false e z t) p = edit false e z p by simp [edit]] at eq
  rw [piece,fixed,eq,mul_left_comm]

omit [Fintype E] in
theorem repaired (S : Finset I) (C : I → I → K) (i : I) (hi : i ∈ S)
    (D : Table E K w →ₗ[K] Table E K w)
    (eq : D (v i) = ∑ j ∈ univ \ S, C i j • D (v j)) :
    D (right S C v i) = 0 := by
  simp only [right,hi,↓reduceIte,map_sub,map_sum,map_smul,eq,sub_self]

end Shear
open Shear

theorem Preferred.defect_test (h : Preferred penalty m o a u v)
    (S : Finset I) (C : I → I → K) (ok : Shear.Admissible S a C) (side : I → Bool)
    (e : ↥S → E) (b d : ↥S → Fin w → K) (p : ↥S → Fin w)
    (back : ∀ i : ↥S, e i ∈ backwards (a i))
    (norm : ∀ i, ∑ t, d i t * b i t = 1)
    (borrow : ∀ i : ↥S, let D := Shear.defect (a i) o (e i) (p i) (b i)
      D (v i) = ∑ j ∈ univ \ S, C i j • D (v j)) :
    let U := Shear.left S C u
    let V := Shear.right S C v
    LinearIndependent K (fun i : ↥S => (outside S o a U V side).mkQ
      (Motion.rivals a o U V i (e i) (Motion.dyad (b i) (d i)))) := by
  intro U V
  refine (h.shear S C ok).joint_rivals S side e b d back (fun i => ?_) norm
  exact Shear.aligned (back i) _ _ (Shear.repaired S C i i.property
    (Shear.defect (a i) o (e i) (p i) (b i)) (borrow i))

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
