import DeltaCircuitAlgebraicComplexity.ValiantWireRankWitness
import DeltaCircuitAlgebraicComplexity.ValiantWireLayerLimit

/-! A wrong matching can have rank one at a fully crossing cut and
full target-block rank under every schedule. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Crossed
open Finset Matrix
open scoped Classical

variable {J D K : Type} [Fintype J] [Fintype D] [Field K] {w : ℕ}

abbrev W (J D : Type) := J × (D × Bool)

def native (J D : Type) : Ends (W J D) Bool :=
  LayerLimit.opposite (fun e => e.2.2)

def checkSide (K : Type) [Field K] (b : Bool) (z : Ends (W J D) (Fin w)) : K :=
  if ∀ j e, z.1 (j,e,b) = z.2 (j,e,!b) then 1 else 0

def crossed (K : Type) [Field K] (z : Ends (W J D) (Fin w)) : K :=
  checkSide K false z * checkSide K true z

theorem cheap (J D K : Type) [Fintype J] [Fintype D] [Field K] (w : ℕ) :
    cutRank (native J D) (crossed K (J := J) (D := D) (w := w)) ≤ 1 := by
  apply cutRank_le
  have split (x y : Ends (W J D) (Fin w)) :
      crossed K (splice (native J D) x y) = checkSide K false x * checkSide K true y := by
    simp [crossed,checkSide,splice,native,LayerLimit.opposite]
  simp only [split]
  exact Separated.single _ _

theorem crossed_iff (K : Type) [Field K] (z : Ends (W J D) (Fin w)) :
    crossed K z = if ∀ j e b, z.1 (j,e,b) = z.2 (j,e,!b) then 1 else 0 := by
  have both : (∀ j e b, z.1 (j,e,b) = z.2 (j,e,!b)) ↔
      (∀ j e, z.1 (j,e,false) = z.2 (j,e,true)) ∧
      (∀ j e, z.1 (j,e,true) = z.2 (j,e,false)) := by
    constructor
    · exact fun h => ⟨fun j e => h j e false,fun j e => h j e true⟩
    · rintro ⟨a,b⟩ j e s
      cases s
      · exact a j e
      · exact b j e
  simp only [crossed,checkSide,Bool.not_false,Bool.not_true,both]
  split_ifs <;> simp_all

omit [Fintype J] [Fintype D] in
theorem diagonal {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix Y Y K)
    (pad : X → Y) (test : ∀ x y : X, M (pad x) (pad y) = if x = y then 1 else 0) :
    Fintype.card X ≤ M.rank := by
  have id : M.submatrix pad pad = 1 := by
    ext x y
    rw [Matrix.one_apply]
    exact test x y
  have le := M.rank_submatrix_le pad pad
  rwa [id,Matrix.rank_one] at le

omit [Fintype J] [Fintype D] in
theorem diag_cut {E X : Type} [Fintype E] [Fintype X] (r : Ends E Bool)
    (F : Ends E (Fin w) → K) (pad : X → Ends E (Fin w))
    (h : ∀ x y, F (splice r (pad x) (pad y)) = if x = y then 1 else 0) :
    Fintype.card X ≤ cutRank r F :=
  diagonal (Matrix.of fun x y => F (splice r x y)) pad h

/-- The diagonal submatrix uses the same two input families on both
sides, in either order. All blocks except the target are constant. -/
theorem high (K : Type) [Field K] {time : J → ℕ} {r : Ends (W J D) Bool} {j : J} {s : Bool} {B : J → Prop}
    (h : ReadAt time r j s B) (pos : 0 < w) :
    w ^ Fintype.card (D × Bool) ≤ cutRank r (crossed K (w := w)) := by
  let X := (D × Bool) → Fin w
  let pad (x : X) : Ends (W J D) (Fin w) :=
    (fun e => if e.1 = j then x e.2 else ⟨0,pos⟩,
     fun e => if e.1 = j then x (e.2.1,!e.2.2) else ⟨0,pos⟩)
  have same (x y : X) :
      (∀ k e b, (splice r (pad x) (pad y)).1 (k,e,b) =
        (splice r (pad x) (pad y)).2 (k,e,!b)) ↔ x = y := by
    constructor
    · intro eq
      funext ⟨e,b⟩
      have row : r.1 (j,e,b) ≠ s := fun t => (h.rows j (e,b) t).1 rfl
      have col := (h.block j (e,!b)).mpr h.seen
      have atj := eq j e b
      cases s <;> cases t : r.1 (j,e,b) <;> simp [splice,pad,col,t] at row atj <;>
        first | exact atj | exact atj.symm
    · rintro rfl k e b
      rw [splice_same]
      simp [pad]
  have size : Fintype.card X = w ^ Fintype.card (D × Bool) := by simp [X]
  apply size.symm.trans_le
  apply diag_cut r _ pad
  intro x y
  rw [crossed_iff]
  by_cases p : x = y
  · rw [ite_eq_left p,ite_eq_left ((same x y).mpr p)]
  · rw [ite_eq_right p,ite_eq_right (mt (same x y).mp p)]

theorem avoid (K : Type) [Field K] [Nonempty J] [Nonempty D] {z : Ends (W J D) (Fin w)}
    (diff : ∀ j e, z.1 (j,e,false) ≠ z.2 (j,e,true)) : crossed K z = 0 := by
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  obtain ⟨e⟩ := (inferInstance : Nonempty D)
  rw [crossed_iff,ite_eq_right (fun h => diff j e (h j e false))]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Crossed
