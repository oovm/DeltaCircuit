import DeltaCircuitAlgebraicComplexity.ValiantWireEliminate

/-! Some layer alone must pay for a full alphabet. Earlier column
coordinates can occur freely, on either side of every later product. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Peel
open Finset
open scoped Classical

variable {K Q J I : Type} [Field K] [Fintype Q] [Fintype J] [Fintype I]

/-- At its last column the selected factor does not yet have the corresponding
row value. Other row values tied for the same time are allowed. -/
structure Schedule (time : J → ℕ) (d : I → J) (A B : I → J → Prop) : Prop where
  rows : ∀ i j, A i j → j ≠ d i ∧ time j ≤ time (d i)
  cols : ∀ i j, B i j → j = d i ∨ time j < time (d i)
  seen : ∀ i, B i (d i)

variable {time : J → ℕ} {d : I → J} {A B : I → J → Prop}

def alive (time : J → ℕ) (k : ℕ) := univ.filter (fun j => k ≤ time j)

def Stage (K Q : Type) [Field K]
    (time : J → ℕ) (d : I → J) (A B : I → J → Prop) (k : ℕ) : Prop :=
  ∃ U V : I → (J → Q) → (J → Q) → K,
    (∀ i, Local (alive time k) (A i) (B i) (U i)) ∧
    (∀ i, Local (alive time k) (fun _ => True) (fun j => ¬ B i j) (V i)) ∧
    ∀ x y, delta K (alive time k) x y =
      ∑ i, if k ≤ time (d i) then U i x y * V i x y else 0

theorem Stage.next {k : ℕ} (h : Stage K Q time d A B k)
    (order : Schedule time d A B)
    (small : Fintype.card {i : I // time (d i) = k} < Fintype.card Q) :
    Stage K Q time d A B (k+1) := by
  obtain ⟨U,V,hu,hv,eq⟩ := h
  let L := univ.filter (fun j => time j = k)
  let C := {i : I // time (d i) = k}
  have here (j : J) : j ∈ L.toList ↔ time j = k := by simp [L]
  have sub : L.toList.toFinset ⊆ alive time k := by
    intro j hj
    simp only [List.mem_toFinset,here] at hj
    simp [alive,hj]
  have rem : alive time k \ L.toList.toFinset = alive time (k+1) := by
    ext j
    simp [alive,L]
    omega
  obtain ⟨a,f,norm,kill⟩ := eliminate (S := alive time k) L.toList (fun i : C => d i.val)
    (fun i => U i.val) (fun i => V i.val) (fun i => A i.val) (fun i => B i.val)
    (fun i => hu i.val) (fun i => hv i.val)
    (fun i j hj x => by
      obtain ⟨ne,le⟩ := order.rows _ _ x
      have lo := (mem_filter.mp hj).2
      exact ⟨ne,(here j).mpr (le_antisymm (le.trans_eq i.property) lo)⟩)
    (fun i j hj y => by
      rcases order.cols _ _ y with e|e
      · exact e
      · exact False.elim ((not_lt_of_ge (mem_filter.mp hj).2) (e.trans_eq i.property)))
    (fun i => order.seen i.val) (fun i => (here _).mpr i.property) small
  choose U' V' hu' hv' prod using fun i => run_product (hu i) (hv i) a f L.toList
  rw [rem] at hu' hv'
  refine ⟨U',V',hu',hv',fun x y => ?_⟩
  have test := run_delta (S := alive time k) a f norm L.toList L.nodup_toList sub
  rw [rem] at test
  rw [← test,show delta K (alive time k) =
    (fun x y => ∑ i, if k ≤ time (d i) then U i x y * V i x y else 0) from
    funext fun x => funext (eq x)]
  let g (i : I) (x y : J → Q) := if k ≤ time (d i) then U i x y * V i x y else 0
  refine (run_sum a f L.toList g x y).trans ?_
  apply sum_congr rfl
  intro i _
  by_cases e : time (d i) = k
  · have cut := kill ⟨i,e⟩
    simp only [g,e,le_refl,↓reduceIte,Nat.not_succ_le_self]
    exact congrFun (congrFun cut x) y
  · by_cases lt : time (d i) < k
    · simp only [g,not_le.mpr lt,not_le.mpr (lt.trans (Nat.lt_succ_self k)),↓reduceIte,run_zero]
    · have gt : k+1 ≤ time (d i) := by omega
      simp only [g,gt,show k ≤ time (d i) by omega,↓reduceIte]
      exact prod i x y

theorem crowded (start : Stage K Q time d A B 0) (order : Schedule time d A B) :
    ∃ k : ℕ, Fintype.card Q ≤ Fintype.card {i : I // time (d i) = k} := by
  by_contra! small
  have all (k : ℕ) : Stage K Q time d A B k := by
    induction k with
    | zero => exact start
    | succ k ih => exact ih.next order (small k)
  let k := univ.sup time + 1
  obtain ⟨_,_,_,_,eq⟩ := all k
  have late (i : I) : ¬ k ≤ time (d i) :=
    Nat.not_succ_le_self _ ∘ (fun h => h.trans (le_sup (f := time) (mem_univ (d i))))
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (small 0)
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp pos
  have endEq := eq (fun _ => q) (fun _ => q)
  simp [late,delta] at endEq

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Peel
