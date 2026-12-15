import DeltaCircuitAlgebraicComplexity.ValiantWireMotionSides

/-! Project onto a prescribed first-end direction. When that direction
already contains every first-end fibre, the transported product is
separated after reversing the chosen backward wire. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Motion
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E : Type} [Field K] {w : ℕ} {e : E} {c : Ends E Bool}
  {o : Input E w} {U V : Table E K w} {M : Fin w → Fin w → K}

def along (e : E) (b : Fin w → K) (F : Table E K w) : Prop :=
  ∀ z, ∃ k : K, ∀ t, F (edit false e z t) = b t * k

def dyad (b d : Fin w → K) (x y : Fin w) := b x * d y

variable {b d : Fin w → K} {F : Table E K w}

theorem fixed (line : along e b F) (norm : ∑ t, d t * b t = 1) :
    shift false e (dyad b d) F = F := by
  funext z
  obtain ⟨k,eq⟩ := line z
  have back : edit false e z (z.1 e) = z := by simp [edit]
  have val := eq (z.1 e)
  rw [back] at val
  change (∑ t, b (z.1 e) * d t * F (edit false e z t)) = _
  simp only [eq,mul_assoc,← mul_sum]
  rw [← Finset.sum_congr (s₂ := univ) rfl (fun t _ => mul_assoc (d t) (b t) k),
    ← sum_mul,norm,one_mul,val]

theorem reverse_splice [Fintype E] (back : e ∈ backwards c)
    (x y : Input E w) (t k : Fin w) :
    edit false e (edit true e (splice (straight c {e}) x y) t) k =
      splice c (edit true e x t) (edit false e y k) := by
  obtain ⟨l,r⟩ := (mem_filter.mp back).2
  apply Prod.ext <;> funext j <;> by_cases h : j = e
  all_goals simp [edit,straight,orient,splice,h,l,r]

theorem turned [Fintype E] (back : e ∈ backwards c)
    (line : along e b (piece c o U V)) (norm : ∑ t, d t * b t = 1) :
    cutRank (straight c {e}) (move e (dyad b d) (piece c o U V)) ≤ 1 := by
  rw [move,fixed line norm,sub_self,zero_add]
  obtain ⟨l,r⟩ := (mem_filter.mp back).2
  apply cutRank_le
  let L (x : Input E w) := b (x.1 e) * ∑ t, b t * U (splice c (edit true e x t) o)
  let R (y : Input E w) := d (y.2 e) * ∑ k, d k * V (splice c o (edit false e y k))
  refine ⟨Unit,inferInstance,fun _ => L,fun _ => R,by simp,fun x y => ?_⟩
  let z := splice (straight c {e}) x y
  have xx : z.1 e = x.1 e := by simp [z,straight,splice,orient,r]
  have yy : z.2 e = y.2 e := by simp [z,straight,splice,orient,l]
  have term (t : Fin w) :
      piece c o U V (edit true e z t) =
      b (x.1 e) * (U (splice c (edit true e x t) o) *
        ∑ k, d k * V (splice c o (edit false e y k))) := by
    have step := congrFun (fixed line norm) (edit true e z t)
    rw [← step]
    change (∑ k, b (z.1 e) * d k * piece c o U V (edit false e (edit true e z t) k)) = _
    rw [xx]
    simp only [z,reverse_splice back,piece,splice_left,splice_right,mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [Fintype.sum_unique]
  change (∑ t, b t * d (z.2 e) * piece c o U V (edit true e z t)) = L x * R y
  rw [yy]
  unfold L R
  simp only [term,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun k _ => by ring

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Motion
