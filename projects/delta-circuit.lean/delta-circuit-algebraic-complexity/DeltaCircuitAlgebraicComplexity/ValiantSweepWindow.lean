import DeltaCircuitAlgebraicComplexity.ValiantSweepContactFormula
import DeltaCircuitAlgebraicComplexity.ValiantSweepDistance

/-! Choose an arbitrary subset of a cut's edges. Require equality
everywhere else. This costs one label per outside word and makes the
two path indices recoverable from the actual port assignment. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W K : Type} [Field K] {d b k : ℕ} {c : Side} {S : Finset (Fin d)}
  {F : Ports W d → K}

def outsideWord (S : Finset (Fin d)) (x : PathWord W d) : {i // i ∉ S} → W :=
  fun i => x i.val

def window (S : Finset (Fin d)) (c : Side) (F : Ports W d → K) (x y : PathWord W d) :=
  if outsideWord S x = outsideWord S y then F (join c (line x) (line y)) else 0

theorem window_inj (sub : S ⊆ across d c) {x y u v : PathWord W d}
    (xy : outsideWord S x = outsideWord S y) (uv : outsideWord S u = outsideWord S v)
    (same : join c (line x) (line y) = join c (line u) (line v)) : x = u ∧ y = v := by
  have both (i : Fin d) : x i = u i ∧ y i = v i := by
    have l := congrFun (congrArg Prod.fst same) i
    have r := congrFun (congrArg Prod.snd same) i
    by_cases hi : i ∈ S
    · have flip := (mem_filter.mp (sub hi)).2
      cases e : c i.val <;> cases h : c (i.val+1) <;>
        simp [join,line,e,h] at flip l r <;> first | exact ⟨l,r⟩ | exact ⟨r,l⟩
    · have a : x i = y i := congrFun xy ⟨i,hi⟩
      have b : u i = v i := congrFun uv ⟨i,hi⟩
      simp [join,line,a,b] at l
      exact ⟨a.trans (l.trans b.symm),l⟩
  exact ⟨funext fun i => (both i).1,funext fun i => (both i).2⟩

theorem window_breaks (sub : S ⊆ across d c) {x y : PathWord W d}
    (xy : outsideWord S x = outsideWord S y) :
    breaksAt (join c (line x) (line y)) = S.filter fun i => x i ≠ y i := by
  ext i
  simp only [breaksAt,mem_filter,mem_univ,true_and]
  by_cases hi : i ∈ S
  · have flip := (mem_filter.mp (sub hi)).2
    cases e : c i.val <;> cases h : c (i.val+1) <;>
      simp [join,line,hi,e,h] at flip ⊢
    exact ne_comm
  · have a : x i = y i := congrFun xy ⟨i,hi⟩
    simp [join,line,a,hi]

variable [Fintype W]

theorem window_cost (S : Finset (Fin d)) (low : Readable c b F) :
    ∃ r ≤ Fintype.card W^(d-S.card) * b, Separated (window S c F) r := by
  let A := {i // i ∉ S} → W
  let hit := fun t : A => fun x : PathWord W d => if outsideWord S x = t then (1 : K) else 0
  have mask : Separated (fun x y : PathWord W d =>
      if outsideWord S x = outsideWord S y then (1 : K) else 0) (Fintype.card W^(d-S.card)) := by
    refine ⟨A,inferInstance,hit,hit,?_,?_⟩
    · simp [A,Fintype.card_subtype_compl]
    intro x y
    rw [sum_eq_single (outsideWord S x)]
    · simp [hit,eq_comm]
    · intro t _ ne
      simp [hit,ne.symm]
    · simp
  obtain ⟨n,le,rep⟩ := low
  refine ⟨_,Nat.mul_le_mul_left _ le,?_⟩
  have h := mask.mul (pull_table rep line line)
  convert h using 1
  funext x y
  by_cases same : outsideWord S x = outsideWord S y <;> simp [window,cutTable,same]

def windowNear (S : Finset (Fin d)) (k : ℕ) (x : PathWord W d) :=
  (S.powersetCard k).biUnion fun T => fixedAt x (Sᶜ ∪ T)

theorem window_near_card (S : Finset (Fin d)) (k : ℕ) (x : PathWord W d) :
    (windowNear S k x).card ≤ S.card.choose k * Fintype.card W ^ (S.card-k) := by
  rw [← card_powersetCard]
  apply card_biUnion_le_card_mul
  intro T ht
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
  have dis : Disjoint Sᶜ T := disjoint_left.mpr fun _ hi hj => (mem_compl.mp hi) (sub hj)
  apply (fixed_card x _).trans
  rw [card_union_of_disjoint dis,card_compl,Fintype.card_fin,sz]
  have le : S.card ≤ d := by simpa using card_le_univ S
  rw [show d - (d - S.card + k) = S.card - k by omega]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
