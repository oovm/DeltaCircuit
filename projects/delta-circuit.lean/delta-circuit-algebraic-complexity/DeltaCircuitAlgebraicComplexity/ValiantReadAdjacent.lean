import DeltaCircuitAlgebraicComplexity.ValiantReadConstruction

/-! Place the top split between two prescribed neighboring matrices.
The other subtrees may be large. Every variable in both matrices
occurs exactly once in the same formula. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

open Quartic
variable {I Q : Type} [Fintype Q] [DecidableEq Q]

theorem adjacent (K : Type) [Field K] (l u : List I) (i j : I) (a b : Q)
    (nd : ((l++[i])++(j::u)).Nodup) :
    ∃ R, Build (entry K ((l++[i])++(j::u)) a b) R ∧
      ∀ x y, R (i,x,y) = 1 ∧ R (j,x,y) = 1 := by
  obtain ⟨left,right,dis⟩ := List.nodup_append.mp nd
  have ni : i ∉ l := fun hi => (List.nodup_append.mp left).2.2 i hi i (by simp) rfl
  have nj := (List.nodup_cons.mp right).1
  have ii : i ∉ j::u := fun h => dis i (by simp) i h rfl
  have jj : j ∉ l++[i] := fun h => dis j h j (by simp) rfl
  choose P okP valueP awayP using fun z : Q => back K i l z b ni
  choose Q' okQ valueQ awayQ using fun z : Q => front K j u a z nj
  rw [entry_append]
  refine ⟨_,Build.sum univ _ (fun z => Q' z + P z) (fun z => (okQ z).mul (okP z)),?_⟩
  intro x y
  constructor
  · simp [fun z => awayQ z (i,x,y) ii,valueP]
  · simp [fun z => awayP z (j,x,y) jj,valueQ]

theorem split_slots {n : ℕ} (l r : State n) (next : l.val+1 = r.val) :
    ∃ L U, slots n = (L++[some l])++(some r::U) := by
  have a : l.val < (slots n).length := by simp [slots]
  have b : r.val < (slots n).length := by simp [slots]
  have atL : (slots n)[l.val] = some l := by
    have lt : l.val < (List.ofFn (fun i : Fin (n+1) => some i)).length := by
      rw [List.length_ofFn]; exact l.isLt
    simp only [slots,List.getElem_append_left lt,List.getElem_ofFn]
  have atR : (slots n)[r.val] = some r := by
    have lt : r.val < (List.ofFn (fun i : Fin (n+1) => some i)).length := by
      rw [List.length_ofFn]; exact r.isLt
    simp only [slots,List.getElem_append_left lt,List.getElem_ofFn]
  refine ⟨(slots n).take l.val,(slots n).drop (r.val+1),?_⟩
  rw [← atL,← atR,← List.take_succ_eq_append_getElem a,
    ← List.drop_eq_getElem_cons b,next,List.take_append_drop]

theorem adjacent_chain (K : Type) [Field K] {n : ℕ} (l r : State n) (next : l.val+1 = r.val) :
    ∃ s R, Ledger (squareEntry K n) s R ∧ ∀ x y, R (some l,x,y) = 1 ∧ R (some r,x,y) = 1 := by
  obtain ⟨L,U,h⟩ := split_slots l r next
  have nd := slots_nodup n
  rw [h] at nd
  obtain ⟨R,⟨s,tree⟩,one⟩ := adjacent K L U (some l) (some r) (0 : State n) 0 nd
  rw [squareEntry,h]
  exact ⟨s,R,tree,one⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
