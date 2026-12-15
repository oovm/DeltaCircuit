import DeltaCircuitAlgebraicComplexity.ValiantWireMixedMinimum
import DeltaCircuitAlgebraicComplexity.ValiantWireDualLocal

/-! A local matrix on one end acts as its transpose on the other
end of the equality tensor. Apply their difference to the entire
decomposition before deciding which outside partners to keep. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

namespace Motion

omit [Fintype E] in
theorem slide (e : E) (M : Fin w → Fin w → K) :
    shift false e M (agree K) = shift true e (flip M) (agree K) := by
  funext z
  by_cases other : ∀ l, l ≠ e → z.1 l = z.2 l
  · have fst (t : Fin w) : (edit false e z t).1 = (edit false e z t).2 ↔ t = z.2 e := by
      refine ⟨fun eq => by simpa [edit] using congrFun eq e,fun eq => ?_⟩
      funext l
      by_cases h : l = e
      · simp [edit,h,eq]
      · simp [edit,h,other l h]
    have snd (t : Fin w) : (edit true e z t).1 = (edit true e z t).2 ↔ t = z.1 e := by
      refine ⟨fun eq => by simpa [edit] using (congrFun eq e).symm,fun eq => ?_⟩
      funext l
      by_cases h : l = e
      · simp [edit,h,eq]
      · simp [edit,h,other l h]
    simp [shift,agree,fst,snd,Dual.read,flip]
  · have bad (s : Bool) (t : Fin w) : agree K (edit s e z t) = 0 := by
      apply ite_eq_right
      intro eq
      apply other
      intro l ne
      cases s <;> simpa [edit,ne] using congrFun eq l
    simp [shift,bad]

def move (e : E) (M : Fin w → Fin w → K) (F : Table E K w) :=
  F - shift false e M F + shift true e (flip M) F

omit [Fintype E] in
theorem total (e : E) (M : Fin w → Fin w → K) (F : I → Table E K w)
    (eq : ∀ z, agree K z = ∑ j, F j z) :
    agree K = ∑ j, move e M (F j) := by
  have test := slide e M
  rw [show (agree K : Table E K w) = fun z => ∑ j, F j z from funext eq] at test
  funext z
  have equal := congrFun test z
  rw [shift_sum,shift_sum] at equal
  simp only [move,Pi.add_apply,Pi.sub_apply,sum_add_distrib,sum_sub_distrib,Finset.sum_apply,eq,equal,sub_add_cancel]

def Repair (e : E) (M : Fin w → Fin w → K) (c : Ends E Bool) (o : Input E w)
    (U V : Table E K w) : Prop :=
  ∃ b f, move e M (piece c o U V) = replace c o U V b f

end Motion
open Motion

theorem Preferred.obstruction (h : Preferred cost m o a u v)
    (i : I) (e : E) (M : Fin w → Fin w → K) (d : Ends E Bool)
    (wd : m ≤ crossings d) (less : cost d < cost (a i))
    (low : cutRank d (move e M (piece (a i) o (u i) (v i))) ≤ 1) :
    ∃ j, j ≠ i ∧ ¬ Repair e M (a j) o (u j) (v j) := by
  by_contra! all
  unfold Repair at all
  choose! side f fixed using all
  let S : Finset I := {i}
  let F := fun j => move e M (piece (a j) o (u j) (v j))
  let G := ∑ j ∈ univ \ S, F j
  have mem : G ∈ outside S o a u v side := by
    refine ⟨f,sum_congr rfl fun j hj => ?_⟩
    exact (fixed j (by simpa [S] using (mem_sdiff.mp hj).2)).symm
  have eq : agree K - G = F i := by
    apply sub_eq_iff_eq_add.mpr
    rw [Motion.total e M (fun j => piece (a j) o (u j) (v j)) h.total,
      ← sum_sdiff (subset_univ S)]
    change G + ∑ j ∈ S, F j = F i + G
    rw [add_comm,sum_singleton]
  have strict := h.strict_residual S side mem d wd (by simpa [S] using less)
  rw [eq,show S.card = 1 from card_singleton _] at strict
  exact strict.not_ge low

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
