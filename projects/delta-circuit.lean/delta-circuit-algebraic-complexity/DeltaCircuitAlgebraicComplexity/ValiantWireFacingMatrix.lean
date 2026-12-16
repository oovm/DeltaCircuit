import DeltaCircuitAlgebraicComplexity.ValiantWireWholeMerge

/-! Exact matrix coordinates for all cuts splitting every wire. The same
orientation is used for the target, the original factors and all repairs. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}

abbrev Word (E : Type) (w : ℕ) := E → Fin w
abbrev Square (E K : Type) (w : ℕ) := Matrix (Word E w) (Word E w) K

def face (s : E → Bool) : Ends E Bool := (s, fun e => !s e)

def dup (x : Word E w) : Input E w := (x,x)

def rowWord (s : E → Bool) (z : Input E w) : Word E w :=
  fun e => if s e then z.2 e else z.1 e

def colWord (s : E → Bool) (z : Input E w) : Word E w :=
  fun e => if s e then z.1 e else z.2 e

def assemble (s : E → Bool) (x y : Word E w) := splice (face s) (dup x) (dup y)

def read (s : E → Bool) (F : Table E K w) : Square E K w :=
  Matrix.of fun x y => F (assemble s x y)

def write (s : E → Bool) (M : Square E K w) : Table E K w :=
  fun z => M (rowWord s z) (colWord s z)

theorem width (s : E → Bool) : crossings (face s) = Fintype.card E := by
  have all : ∀ e, (face s).1 e ≠ (face s).2 e := by
    intro e
    cases h : s e <;> simp [face,h]
  simp [crossings,all]

omit [Fintype E] in
theorem assemble_words (s : E → Bool) (x y : Input E w) :
    assemble s (rowWord s x) (colWord s y) = splice (face s) x y := by
  apply Prod.ext <;> funext e <;> cases h : s e <;>
    simp [assemble,rowWord,colWord,splice,dup,face,h]

omit [Fintype E] in
theorem words_assemble (s : E → Bool) (x y : Word E w) :
    rowWord s (assemble s x y) = x ∧ colWord s (assemble s x y) = y := by
  constructor <;> funext e <;> cases h : s e <;>
    simp [assemble,rowWord,colWord,splice,dup,face,h]

omit [Fintype E] in
theorem write_read (s : E → Bool) (F : Table E K w) : write s (read s F) = F := by
  funext z
  change F (assemble s (rowWord s z) (colWord s z)) = F z
  rw [assemble_words,splice_same]

omit [Fintype E] in
theorem read_write (s : E → Bool) (M : Square E K w) : read s (write s M) = M := by
  ext x y
  change M (rowWord s (assemble s x y)) (colWord s (assemble s x y)) = M x y
  rw [(words_assemble s x y).1,(words_assemble s x y).2]

theorem read_agree (s : E → Bool) : read s (agree K : Table E K w) = 1 := by
  ext x y
  have iff : (assemble s x y).1 = (assemble s x y).2 ↔ x = y := by
    constructor
    · intro h
      funext e
      have val := congrFun h e
      cases hs : s e <;> simp [assemble,splice,dup,face,hs] at val
      all_goals first | exact val | exact val.symm
    · rintro rfl
      rw [assemble,splice_same]
      rfl
  simp [read,agree,iff,Matrix.one_apply]

theorem cut_rank (s : E → Bool) (F : Table E K w) :
    cutRank (face s) F = (read s F).rank := by
  let A := Matrix.of fun x y => F (splice (face s) x y)
  have eq : A = (read s F).submatrix (rowWord s) (colWord s) := by
    ext x y
    simp only [A,read,Matrix.submatrix_apply,Matrix.of_apply,assemble_words]
  change A.rank = (read s F).rank
  refine le_antisymm ?_ (Matrix.rank_submatrix_le A dup dup)
  rw [eq]
  exact Matrix.rank_submatrix_le _ _ _

theorem exact_target (s : E → Bool) :
    cutRank (face s) (agree K : Table E K w) = w ^ Fintype.card E := by
  rw [cut_rank,read_agree,Matrix.rank_one]
  simp [Word]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
