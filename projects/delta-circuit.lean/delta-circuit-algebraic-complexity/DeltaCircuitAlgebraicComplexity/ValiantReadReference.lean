import DeltaCircuitAlgebraicComplexity.ValiantReadLocalTests
import DeltaCircuitAlgebraicComplexity.ValiantChainBlockRead

/-! The fallback uses every slot once. Its correction is supported on
a single alternating word that takes incompatible self-loops in
the first two consecutive slots. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

variable {K I Q : Type} [Field K] [DecidableEq Q] [Fintype Q]
variable {D : Type} [CommRing D] [Algebra K D]

def loops (K : Type) [Field K] : List I → Q → Q → MvPolynomial (Var I Q) K
  | [], _, _ => 1
  | i::l, v, w => X (i,v,v) * loops K l w v

def allEdges (K : Type) [Field K] (l : List I) : MvPolynomial (Var I Q) K :=
  rectangle K (fun _ => univ) l

def fallback (K : Type) [Field K] (l : List I) (v w a b : Q) : MvPolynomial (Var I Q) K :=
  allEdges K l + C ((if a = b then 1 else 0) - (Fintype.card Q : K)^l.length) * loops K l v w

omit [Fintype Q] in
theorem loops_unit (u : Var I Q → D) (l : List I) (v w : Q)
    (id : ∀ i ∈ l, unitLayer u i) : aeval u (loops K l v w) = 1 := by
  induction l generalizing v w with
  | nil => simp [loops]
  | cons i l ih =>
    rw [loops,map_mul,aeval_X,id i (by simp),ite_eq_left rfl,one_mul]
    exact ih _ _ (fun j hj => id j (by simp [hj]))

theorem all_unit (u : Var I Q → D) (l : List I) (id : ∀ i ∈ l, unitLayer u i) :
    aeval u (allEdges K l) = (Fintype.card Q : D)^l.length := by
  unfold allEdges
  induction l with
  | nil => simp [rectangle]
  | cons i l ih =>
    rw [rectangle,map_mul,map_sum,ih (fun j hj => id j (by simp [hj])),List.length_cons,
      pow_succ',Fintype.sum_prod_type]
    simp [id i (by simp) _ _]

theorem fallback_unit (u : Var I Q → D) (l : List I) (v w a b : Q)
    (id : ∀ i ∈ l, unitLayer u i) :
    aeval u (fallback K l v w a b) = if a = b then 1 else 0 := by
  rw [fallback,map_add,map_mul,aeval_C,all_unit u l id,loops_unit u l v w id]
  split <;> simp

variable [DecidableEq I]

theorem all_word (K : Type) [Field K] (z : I → Q × Q) (l : List I) :
    eval (BlockRead.unit z) (allEdges K l) = 1 := by
  unfold allEdges
  induction l with
  | nil => simp [rectangle]
  | cons i l ih => simp [rectangle,ih,BlockRead.unit]

theorem fallback_word (K : Type) [Field K] {v w : Q} (ne : v ≠ w)
    (i j : I) (l : List I) (a b : Q) (z : I → Q × Q)
    (connect : (z j).2 = (z i).1) :
    eval (BlockRead.unit z) (fallback K (i::j::l) v w a b) = 1 := by
  have vanish : eval (BlockRead.unit z) (loops K (i::j::l) v w) = 0 := by
    by_cases eq : z i = (v,v)
    · have other : z j ≠ (w,w) := by
        intro h
        rw [eq,h] at connect
        exact ne connect.symm
      simp [loops,BlockRead.unit,other]
    · simp [loops,BlockRead.unit,eq]
  rw [fallback,map_add,map_mul,vanish,mul_zero,add_zero,all_word]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
