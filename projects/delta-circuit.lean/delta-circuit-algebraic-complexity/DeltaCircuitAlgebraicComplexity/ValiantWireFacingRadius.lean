import DeltaCircuitAlgebraicComplexity.ValiantWireFacingTwins

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}


variable {F : Table E K w} {r : ℕ}

theorem Passes.face_lower (h : Passes r F) (s : E → Bool)
    (b : Word E w) (J : Finset E) (small : J.card ≤ r) :
    w ^ J.card ≤ (read s F).rank := by
  let j := fill J b
  have one : (read s F).submatrix j j = 1 := by
    ext x y
    have sub : mismatch (assemble s (j x) (j y)) ⊆ J := by
      intro e he
      by_contra off
      have diff := (mem_filter.mp he).2
      cases hs : s e <;> simp [assemble,splice,face,dup,j,fill,off,hs] at diff
    have near := h.near _ ((card_le_card sub).trans small)
    change F (assemble s (j x) (j y)) = _
    rw [near]
    change read s (agree K) (j x) (j y) = _
    have inj : j x = j y ↔ x = y := query_diag J b x y
    rw [read_agree,Matrix.one_apply,Matrix.one_apply]
    by_cases eq : x = y <;> simp [inj,eq]
  have le := (read s F).rank_submatrix_le j j
  rw [one,Matrix.rank_one,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at le
  exact le

/-- Rank cost of a given labeling, regardless of the characteristic of
the coefficient field. The label alphabet need not carry any operations. -/
def compareLabels (K : Type) [Field K] {B : Type} (label : Word E w → B)
    (z : Input E w) : K := if label z.1 = label z.2 then 1 else 0

theorem labels_rank {B : Type} [Fintype B] (label : Word E w → B) :
    (read (fun _ => false) (compareLabels K label)).rank ≤ Fintype.card B := by
  have eq : read (fun _ => false) (compareLabels K label) =
      (1 : Matrix B B K).submatrix label label := by
    ext x y
    simp [read,assemble,splice,dup,face,compareLabels,Matrix.one_apply]
  rw [eq]
  have le := (1 : Matrix B B K).rank_submatrix_le label label
  rwa [Matrix.rank_one] at le

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
