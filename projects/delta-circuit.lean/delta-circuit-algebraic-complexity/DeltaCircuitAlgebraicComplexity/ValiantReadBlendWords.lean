import DeltaCircuitAlgebraicComplexity.ValiantReadBlend

/-! A connected prefix masks arbitrary substitutions of the remaining one-hot edges. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

variable {K I Q : Type} [Field K] [DecidableEq Q] [Fintype Q] [DecidableEq I]

omit [Fintype Q] in
theorem mark_vanish (K : Type) [Field K] {v w : Q} (ne : v ≠ w)
    (i j : I) (z : I → Q × Q) (connect : (z j).2 = (z i).1) :
    eval (BlockRead.unit z) (mark K i j v w) = 0 := by
  by_cases eq : z i = (v,v)
  · have other : z j ≠ (w,w) := by
      intro h
      rw [eq,h] at connect
      exact ne connect.symm
    simp [mark,BlockRead.unit,other]
  · simp [mark,BlockRead.unit,eq]

theorem blend_pair (K : Type) [Field K] {v w : Q} (ne : v ≠ w)
    (i j : I) (l : List I) (k : ℕ) (a b : Q) (z : I → Q × Q)
    (out : (z i).2 = b) (connect : (z j).2 = (z i).1) :
    eval (BlockRead.unit z) (blend K (i::j::l) (k+1) v w a b) =
      eval (BlockRead.unit z) (blend K l k v w a (z j).1) := by
  rw [blend,map_add,map_mul,mark_vanish K ne i j z connect,zero_mul,zero_add,map_sum]
  have step (x : Q) : eval (BlockRead.unit z) (blend K l k v w a x *
      (entry K [i,j] x b - if x = b then mark K i j v w else 0)) =
      if x = (z j).1 then eval (BlockRead.unit z) (blend K l k v w a x) else 0 := by
    rw [map_mul,map_sub,unit_entry,apply_ite (eval (BlockRead.unit z)),
      mark_vanish K ne i j z connect,map_zero]
    simp [wires,out,connect,mul_ite]
  simp_rw [step]
  simp

/-- A connected prefix of length 2k+2 hides every remaining edge. -/
theorem blend_prefix (K : Type) [Field K] {v w : Q} (ne : v ≠ w)
    (l r : List I) (k : ℕ) (long : 2*(k+1) ≤ l.length) (a b c : Q)
    (z : I → Q × Q) (ok : wires z l c b) :
    eval (BlockRead.unit z) (blend K (l ++ r) k v w a b) = 1 := by
  induction k generalizing l b with
  | zero =>
    match l with
    | [] | [_] => simp at long
    | i::j::l =>
      rw [List.cons_append,List.cons_append,blend]
      exact fallback_word K ne _ _ _ _ _ _ ok.2.1
  | succ k ih =>
    match l with
    | [] => simp at long
    | [_] => simp only [List.length_singleton] at long; omega
    | i::j::l =>
      rw [List.cons_append,List.cons_append,blend_pair K ne _ _ _ _ _ _ _ ok.1 ok.2.1]
      exact ih l (by simp only [List.length_cons] at long; omega) _ ok.2.2

theorem blend_legal (K : Type) [Field K] {v w : Q} (ne : v ≠ w)
    (l : List I) (k : ℕ) (long : 2*(k+1) ≤ l.length) (a b : Q)
    (z : I → Q × Q) (ok : wires z l a b) :
    eval (BlockRead.unit z) (blend K l k v w a b) = 1 := by
  simpa using blend_prefix K ne l [] k long a b a z ok

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
