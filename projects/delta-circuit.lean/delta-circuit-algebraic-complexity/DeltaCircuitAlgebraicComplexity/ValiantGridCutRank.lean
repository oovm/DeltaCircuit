import DeltaCircuitAlgebraicComplexity.ValiantGridPasting
import DeltaCircuitAlgebraicComplexity.ValiantWeightRank

/-! For each vertex cut the whole table of pasted coefficients, including
repeated rows, has rank exactly two to the number of crossing edges.
An exact deterministic message before the other assignment is revealed
has exactly the same minimum alphabet size. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
open LocalWitness MvPolynomial Matrix

variable {n : ℕ}

instance (c : Cut n) : DecidablePred (cross c) := fun a => by unfold cross; infer_instance

abbrev Boundary (c : Cut n) := {a // cross c a}
abbrev Message (c : Cut n) := Boundary c → Bool

def restrict (c : Cut n) (x : Assignment n) : Message c := fun a => x a.val

def extend (c : Cut n) (z : Message c) : Assignment n :=
  fun a => if h : cross c a then z ⟨a,h⟩ else false

theorem undo (c : Cut n) (z : Message c) : restrict c (extend c z) = z := by
  funext a
  simp [restrict,extend,a.property]

def table (K : Type) [Field K] (c : Cut n) : Matrix (Assignment n) (Assignment n) K :=
  Matrix.of fun x y => (partition K (wire n)).coeff (addr (paste c x y))

theorem agreement (c : Cut n) (x y : Assignment n) :
    (∀ a, cross c a → x a = y a) ↔ restrict c x = restrict c y :=
  ⟨fun h => funext fun a => h a a.property,fun h a ha => congrFun h ⟨a,ha⟩⟩

theorem entry (K : Type) [Field K] (c : Cut n) (x y : Assignment n) :
    table K c x y = if restrict c x = restrict c y then 1 else 0 := by
  classical
  simp only [table,of_apply,pasted_coeff,agreement]

theorem cut_rank (K : Type) [Field K] (c : Cut n) :
    (table K c).rank = 2^Fintype.card (Boundary c) := by
  classical
  have diag : table K c = (1 : Matrix (Message c) (Message c) K).submatrix (restrict c) (restrict c) := by
    ext x y
    rw [entry,submatrix_apply,Matrix.one_apply]
  have unit : (table K c).submatrix (extend c) (extend c) = 1 := by
    ext x y
    rw [submatrix_apply,entry,undo,undo,Matrix.one_apply]
  have lo := rank_submatrix_le (table K c) (extend c) (extend c)
  rw [unit,rank_one] at lo
  have hi := rank_submatrix_le (1 : Matrix (Message c) (Message c) K) (restrict c) (restrict c)
  rw [← diag,rank_one] at hi
  simpa [Message] using le_antisymm hi lo

/-- The sender cannot wait to see the right-hand assignment. -/
def Answers {B K : Type} [Field K] (c : Cut n) (send : Assignment n → B)
    (reply : B → Assignment n → K) : Prop := ∀ x y, reply (send x) y = table K c x y

theorem message_lower {B K : Type} [Fintype B] [Field K] (c : Cut n)
    (send : Assignment n → B) (reply : B → Assignment n → K) (ok : Answers c send reply) :
    2^Fintype.card (Boundary c) ≤ Fintype.card B := by
  have inj : Function.Injective (send ∘ extend c) := by
    intro x y h
    have same := congrArg (fun z => reply z (extend c y)) h
    simp only [Function.comp_apply,ok _ _,entry,undo] at same
    by_contra ne
    simp [ne] at same
  simpa [Message] using Fintype.card_le_of_injective _ inj

theorem message_upper (K : Type) [Field K] (c : Cut n) :
    ∃ reply : Message c → Assignment n → K, Answers c (restrict c) reply := by
  exact ⟨fun z y => if z = restrict c y then 1 else 0,fun x y => (entry K c x y).symm⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
