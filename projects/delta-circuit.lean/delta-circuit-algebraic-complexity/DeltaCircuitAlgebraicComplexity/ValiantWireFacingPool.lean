import DeltaCircuitAlgebraicComplexity.ValiantWireFacingPartners

/-! Actual matrices provided by the unselected terms. The two pools
may overlap. All uses of an index preserve the same fixed factor. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}

variable {s : E → Bool} {P Q : Square E K w}

def canMixRight (s : E → Bool) (W : Submodule K (Table E K w)) (A : Square E K w) : Prop :=
  ∀ M, write s (A * M) ∈ W

def canMixLeft (s : E → Bool) (W : Submodule K (Table E K w)) (A : Square E K w) : Prop :=
  ∀ M, write s (M * A) ∈ W

omit [Fintype E] in
theorem write_sum {T : Type} (s : E → Bool) (L : Finset T) (A : T → Square E K w) :
    write s (∑ i ∈ L, A i) = ∑ i ∈ L, write s (A i) := by
  funext z
  simp only [write,Matrix.sum_apply,Finset.sum_apply]

def raw (s : E → Bool) (o : Input E w) (a : I → Ends E Bool) (u v : I → Table E K w)
    (i : I) := read s (piece (a i) o (u i) (v i))

theorem right_pool (L : Finset I) (away : ∀ i ∈ L, i ∉ S)
    (cover : ∀ i ∈ L, seesCols s (a i) (side i)) (B : I → Square E K w) :
    canMixRight s (outside S o a u v side) (∑ i ∈ L, raw s o a u v i * B i) := by
  intro M
  rw [Matrix.sum_mul,write_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [mul_assoc]
  apply outside_partner (away i hi) side
  obtain ⟨f,eq⟩ := Motion.in_partner (c := a i) (o := o) (U := u i) (V := v i) (side i)
  change replace (a i) o (u i) (v i) (side i) f = _ at eq
  unfold raw
  rw [← eq]
  exact mix_columns (cover i hi) f _

theorem left_pool (R : Finset I) (away : ∀ i ∈ R, i ∉ S)
    (cover : ∀ i ∈ R, seesRows s (a i) (side i)) (B : I → Square E K w) :
    canMixLeft s (outside S o a u v side) (∑ i ∈ R, B i * raw s o a u v i) := by
  intro M
  rw [Matrix.mul_sum,write_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [← mul_assoc]
  apply outside_partner (away i hi) side
  obtain ⟨f,eq⟩ := Motion.in_partner (c := a i) (o := o) (U := u i) (V := v i) (side i)
  change replace (a i) o (u i) (v i) (side i) f = _ at eq
  unfold raw
  rw [← eq]
  exact mix_rows (cover i hi) f _

theorem pools_free (L R : Finset I) (left : ∀ i ∈ L, i ∉ S)
    (right : ∀ i ∈ R, i ∉ S) (cols : ∀ i ∈ L, seesCols s (a i) (side i))
    (rows : ∀ i ∈ R, seesRows s (a i) (side i)) (A B : I → Square E K w) :
    Free s (outside S o a u v side) (1 - ∑ i ∈ L, raw s o a u v i * A i)
      (1 - ∑ i ∈ R, B i * raw s o a u v i) := by
  unfold Free
  rw [sub_sub_cancel,sub_sub_cancel]
  exact ⟨right_pool L left cols A,left_pool R right rows B⟩

theorem pooled_gap (h : Concentrated m o a u v) (wide : m ≤ Fintype.card E)
    (whole : Linked a S) (mix : Diverse a S)
    (L R : Finset I) (left : ∀ i ∈ L, i ∉ S) (right : ∀ i ∈ R, i ∉ S)
    (cols : ∀ i ∈ L, seesCols s (a i) (side i))
    (rows : ∀ i ∈ R, seesRows s (a i) (side i)) (A B : I → Square E K w)
    {G : Table E K w} (hg : G ∈ outside S o a u v side) :
    S.card < ((1 - ∑ i ∈ L, raw s o a u v i * A i) * (1 - read s G) *
      (1 - ∑ i ∈ R, B i * raw s o a u v i)).rank :=
  whole_bound h wide whole mix (pools_free L R left right cols rows A B) hg

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
