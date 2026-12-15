import DeltaCircuitAlgebraicComplexity.ValiantWireResidualRank

/-! Fix both ends of every selected wire, then restore just the local
equality indicator. A term reading the whole block on one side can do
this by replacing that one factor. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E : Type} [Field K] {w : ℕ} {o : Input E w}

def onBlock (K : Type) [Field K] (J : Set E) (z : Input E w) : K :=
  if ∀ e ∈ J, z.1 e = z.2 e then 1 else 0

def install (J : Set E) (s z : Input E w) : Input E w :=
  (fun e => if e ∈ J then s.1 e else z.1 e, fun e => if e ∈ J then s.2 e else z.2 e)

def reinsert (J : Set E) (s : Input E w) : Table E K w →ₗ[K] Table E K w where
  toFun F := fun z => onBlock K J z * F (install J s z)
  map_add' F G := by funext z; exact mul_add _ _ _
  map_smul' t F := by funext z; exact mul_left_comm _ _ _

theorem reinsert_agree (J : Set E) (s : Input E w) :
    reinsert J s (agree K) = onBlock K J s • agree K := by
  funext z
  have test : (install J s z).1 = (install J s z).2 ↔
      (∀ e ∈ J, s.1 e = s.2 e) ∧ (∀ e ∉ J, z.1 e = z.2 e) := by
    constructor
    · intro eq
      exact ⟨fun e he => by simpa [install,he] using congrFun eq e,
        fun e he => by simpa [install,he] using congrFun eq e⟩
    · rintro ⟨left,right⟩
      funext e
      by_cases he : e ∈ J
      · simp [install,he,left e he]
      · simp [install,he,right e he]
  have split : z.1 = z.2 ↔
      (∀ e ∈ J, z.1 e = z.2 e) ∧ (∀ e ∉ J, z.1 e = z.2 e) := by
    refine ⟨fun eq => ⟨fun e _ => congrFun eq e,fun e _ => congrFun eq e⟩,?_⟩
    rintro ⟨left,right⟩
    exact funext fun e => if he : e ∈ J then left e he else right e he
  change onBlock K J z * agree K (install J s z) = onBlock K J s * agree K z
  simp only [agree,onBlock,test,split]
  split_ifs <;> simp_all

/-- The flag specifies the factor to rewrite, as in replace. -/
def readsBlock (J : Set E) (c : Ends E Bool) (b : Bool) : Prop :=
  ∀ e ∈ J, c.1 e = !b ∧ c.2 e = !b

theorem reinsert_piece (J : Set E) (s : Input E w) (c : Ends E Bool)
    (u v : Table E K w) (b : Bool) (reads : readsBlock J c b) :
    reinsert J s (piece c o u v) =
      replace c o u v b (reinsert J s (if b then u else v)) := by
  funext z
  have mask (p q : Input E w) : onBlock K J (splice c p q) =
      onBlock K J (if b then p else q) := by
    unfold onBlock
    congr 1
    apply propext
    apply forall_congr'
    intro e
    apply forall_congr'
    intro he
    cases b <;> simp [splice,(reads e he).1,(reads e he).2]
  have left : splice c (install J s z) o =
      if b then install J s (splice c z o) else splice c z o := by
    apply Prod.ext <;> funext e <;> by_cases he : e ∈ J
    all_goals
      cases b
      all_goals first | simp [install,splice,he,(reads e he).1,(reads e he).2] | simp [install,splice,he]
  have right : splice c o (install J s z) =
      if b then splice c o z else install J s (splice c o z) := by
    apply Prod.ext <;> funext e <;> by_cases he : e ∈ J
    all_goals
      cases b
      all_goals first | simp [install,splice,he,(reads e he).1,(reads e he).2] | simp [install,splice,he]
  cases b <;> simp [reinsert,piece,replace,left,right,mask,mul_assoc,mul_left_comm]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
