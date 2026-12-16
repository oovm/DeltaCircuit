import Mathlib.Algebra.CharP.Two
import DeltaCircuitAlgebraicComplexity.ValiantWireFacingMoments

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}


variable {L : Type} [Field L] [CharP L 2] {r : ℕ}

/-- Swapping arbitrary pairs preserves equality of the two syndromes,
even though it need not preserve the individual syndromes. -/
theorem moments_flip (a : E → L) (b : Fin w → L) (r : ℕ) (s : E → Bool)
    (z : Input E w) :
    compareLabels K (moments r a b) (orient s z) = compareLabels K (moments r a b) z := by
  have iff : moments r a b (orient s z).1 = moments r a b (orient s z).2 ↔
      moments r a b z.1 = moments r a b z.2 := by
    rw [funext_iff,funext_iff]
    apply forall_congr'
    intro i
    refine CharTwo.add_eq_zero.symm.trans (Iff.trans ?_ CharTwo.add_eq_zero)
    unfold moments
    rw [← sum_add_distrib,← sum_add_distrib]
    apply iff_of_eq
    apply congrArg (fun x : L => x = 0)
    apply sum_congr rfl
    intro e _
    cases h : s e <;> simp [orient,h,add_comm]
  by_cases eq : moments r a b z.1 = moments r a b z.2 <;>
    simp [compareLabels,iff,eq]

omit [Field K] [Fintype E] in
theorem symmetric_read {F : Table E K w} (symm : ∀ s z, F (orient s z) = F z)
    (s : E → Bool) : read s F = read (fun _ => false) F := by
  ext x y
  have swap (t : E → Bool) : assemble t x y = orient t (x,y) := by
    apply Prod.ext <;> funext e <;> cases h : t e <;> simp [orient,assemble,splice,face,dup,h]
  simp only [read,Matrix.of_apply,swap,symm]

theorem moments_exact [CharP K 2] [Fintype L] (size : Fintype.card L = w)
    {a : E → L} {b : Fin w → L} (ha : Function.Injective a) (hb : Function.Injective b)
    (J : Finset E) :
    let F := compareLabels K (moments J.card a b)
    Passes J.card F ∧ ∀ s, (read s F).rank = w^J.card := by
  have pass : Passes J.card (compareLabels K (moments J.card a b)) :=
    passes_of_near (CharTwo.add_self_eq_zero 1) (moments_flip a b _) (moments_near ha hb)
  refine ⟨pass,fun s => le_antisymm ?_ ?_⟩
  · rw [symmetric_read (moments_flip a b _) s]
    simpa only [Fintype.card_fun,Fintype.card_fin,size] using
      (labels_rank (K := K) (moments J.card a b))
  · have pos : 0 < w := size ▸ Fintype.card_pos
    exact pass.face_lower s (fun _ => ⟨0,pos⟩) J le_rfl

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
