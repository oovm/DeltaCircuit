import DeltaCircuitAlgebraicComplexity.ValiantAmplifyProjection

/-! Realize the auxiliary factors by pairs of ordinary independent matrix layers. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
open MvPolynomial Finset
open scoped Classical

open Chain
variable {K I J Q : Type} [Field K] [Fintype Q] [DecidableEq Q] [Zero Q]

abbrev Slot (J I : Type) := J ⊕ (I × Bool)

def pairs (J : Type) (l : List I) : List (Slot J I) :=
  l.flatMap fun i => [.inr (i,true),.inr (i,false)]

def wire (K : Type) [Field K] : Var (Slot J I) Q → MvPolynomial (Input (Var J Q) I Q) K
  | (.inl j,a,b) => X (.inl (j,a,b))
  | (.inr (i,true),a,b) => if b = 0 then X (.inr (i,a)) else 0
  | (.inr (_,false),a,_) => if a = 0 then 1 else 0

omit [Fintype Q] in
theorem wire_simple (K : Type) [Field K] : Simple (wire (J := J) (I := I) (Q := Q) K) := by
  rintro (⟨j|⟨i,_|_⟩,a,b⟩)
  · exact .inr ⟨_,rfl⟩
  · by_cases e : a = 0
    · exact .inl ⟨1,by simp [wire,e]⟩
    · exact .inl ⟨0,by simp [wire,e]⟩
  · by_cases e : b = 0
    · exact .inr ⟨.inr (i,a),by simp [wire,e]⟩
    · exact .inl ⟨0,by simp [wire,e]⟩

theorem wire_base (K I : Type) [Field K] (l : List J) (a b : Q) :
    bind₁ (wire (I := I) K) (entry K (l.map Sum.inl) a b) =
      rename Sum.inl (entry K l a b) := by
  induction l generalizing b with
  | nil => rw [List.map_nil,entry,entry]; split <;> simp
  | cons j l ih =>
    rw [List.map_cons,entry,entry,map_sum,map_sum]
    exact sum_congr rfl fun x _ => by rw [map_mul,map_mul,ih,bind₁_X_right,rename_X]; rfl

theorem wire_pair (K : Type) [Field K] (i : I) (l : List (Slot J I)) (a : Q) :
    bind₁ (wire K) (entry K (.inr (i,true) :: .inr (i,false) :: l) a 0) =
      bind₁ (wire K) (entry K l a 0) * ∑ x : Q, X (.inr (i,x)) := by
  rw [entry,map_sum,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [map_mul,bind₁_X_right,entry,map_sum,sum_eq_single_of_mem (0 : Q) (mem_univ _)]
  · simp [wire]
  · intro y _ hy
    simp [wire,hy]

theorem wire_all (K : Type) [Field K] (l : List I) (nd : l.Nodup) (r : List J) (a : Q) :
    bind₁ (wire K) (entry K (pairs J l ++ r.map Sum.inl) a 0) =
      rename Sum.inl (entry K r a 0) * ∏ i ∈ l.toFinset, ∑ x : Q, X (.inr (i,x)) := by
  induction l with
  | nil =>
    simp only [pairs,List.flatMap_nil,List.nil_append,List.toFinset_nil,prod_empty,mul_one]
    exact wire_base K I r a 0
  | cons i l ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [show pairs J (i::l) = .inr (i,true) :: .inr (i,false) :: pairs J l from rfl,
      List.cons_append,List.cons_append,wire_pair,ih rest,List.toFinset_cons,
      prod_insert (by simpa using fresh)]
    ring

theorem wire_tag (K I : Type) [Field K] [Fintype I] (r : List J) (a : Q) :
    bind₁ (wire K) (entry K (pairs J (univ : Finset I).toList ++ r.map Sum.inl) a 0) =
      tag I Q (entry K r a 0) := by
  rw [wire_all K _ (nodup_toList univ),toList_toFinset]
  rfl

end DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
