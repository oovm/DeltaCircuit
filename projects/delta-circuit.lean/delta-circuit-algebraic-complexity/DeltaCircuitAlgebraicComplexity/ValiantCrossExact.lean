import DeltaCircuitAlgebraicComplexity.ValiantCrossAlternating

/-! The alternating construction attains the rectangular tradeoff for every address count and every field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I J : Type} [Field K] [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]

def parallel (K I J : Type) [Field K] [LinearOrder I] [DecidableEq J] :
    EndMat (I × (I × J)) K :=
  Matrix.of fun p q => (1 : EndMat I K) p.1 p.2.1 * (1 : EndMat I K) q.1 q.2.1 *
    (1 : EndMat J K) p.2.2 q.2.2

def exterior (K I J : Type) [Field K] [LinearOrder I] [DecidableEq J] :
    EndMat (I × (I × J)) K :=
  Matrix.of fun p q =>
    ((1 : EndMat I K) p.1 q.1 * (1 : EndMat I K) p.2.1 q.2.1 -
      (1 : EndMat I K) p.2.1 q.1 * (1 : EndMat I K) p.1 q.2.1) *
    (1 : EndMat J K) p.2.2 q.2.2

theorem exterior_joint (K I J : Type) [Field K] [LinearOrder I] [DecidableEq J] :
    Joint (parallel K I J) (exterior K I J) := by
  rintro i j ⟨x,a⟩ ⟨y,b⟩
  have e : (1 : EndMat (I × J) K) (x,a) (y,b) =
      (1 : EndMat I K) x y * (1 : EndMat J K) a b := by
    by_cases h : x = y <;> simp [Matrix.one_apply,h]
  simp only [parallel,exterior,Matrix.of_apply,e]
  rw [show (1 : EndMat I K) j i = (1 : EndMat I K) i j by simp [Matrix.one_apply,eq_comm],
    show (1 : EndMat I K) x i = (1 : EndMat I K) i x by simp [Matrix.one_apply,eq_comm]]
  ring

theorem parallel_bound (K I J : Type) [Field K] [LinearOrder I] [Fintype I]
    [Fintype J] [DecidableEq J] :
    (parallel K I J).rank ≤ Fintype.card J := by
  let f (a : J) (p : I × (I × J)) :=
    (1 : EndMat I K) p.1 p.2.1 * (1 : EndMat J K) a p.2.2
  let W := Submodule.span K (Set.range f)
  have sub : Submodule.span K (Set.range (parallel K I J).row) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,x,a⟩,rfl⟩
    have eq : (parallel K I J).row (i,x,a) = (1 : EndMat I K) i x • f a := by
      funext p
      simp [parallel,f,mul_assoc]
    rw [eq]
    exact W.smul_mem _ (Submodule.subset_span ⟨a,rfl⟩)
  rw [rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono sub).trans (finrank_range_le_card f)

theorem exterior_exact (K I J : Type) [Field K] [LinearOrder I] [Fintype I]
    [Fintype J] [DecidableEq J] :
    (exterior K I J).rank = (Fintype.card I).choose 2 * Fintype.card J := by
  apply le_antisymm
  · apply alternating_bound
    · intro i a
      funext p
      simp [exterior]
    · intro i j a
      funext p
      simp only [Matrix.row_apply,exterior,of_apply,Pi.neg_apply]
      ring
  · exact (exterior_joint K I J).rectangular le_rfl (Fintype.card J)
      (Fintype.card_prod I J) (parallel_bound K I J)

theorem rectangular_iff (K I J : Type) [Field K] [LinearOrder I] [Fintype I]
    [Fintype J] [DecidableEq J] (s : ℕ) :
    (∃ F G : EndMat (I × (I × J)) K, Joint F G ∧ F.rank ≤ Fintype.card J ∧
        G.rank ≤ s) ↔ (Fintype.card I).choose 2 * Fintype.card J ≤ s := by
  constructor
  · rintro ⟨F,G,h,cap,b⟩
    exact (h.rectangular le_rfl _ (Fintype.card_prod I J) cap).trans b
  · intro h
    exact ⟨_,_,exterior_joint K I J,parallel_bound K I J,(exterior_exact K I J).le.trans h⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
