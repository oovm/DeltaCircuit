import DeltaCircuitAlgebraicComplexity.ValiantEndDichotomy
import DeltaCircuitAlgebraicComplexity.ValiantMatchingGap

/-! In a single equality one may charge two batches of trees at
different cuts. The batches need not share shapes or label widths. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain
open Mixed Matching

variable {K Q : Type} [Field K] {h : ℕ}

def leftCut (i : ℕ) : Bool := decide (i ≠ 0)
def rightCut (i : ℕ) : Bool := decide (i < 2)

private theorem left_local (a b : Q) :
    Profile.Local leftCut (fun i (p : Q × Q × Q) => triple a b i p.1 p.2.1 p.2.2) := by
  rintro (_ | _ | i) <;> simp [leftCut, triple]

private theorem right_local (a b : Q) :
    Profile.Local rightCut (fun l (p : Q × Q × Q) => triple a b p.2.1 p.2.2 p.1 l) := by
  rintro (_ | _ | i) <;> simp [rightCut, triple]

variable [Fintype Q]

theorem different_cuts (a b : Q) (ls rs : List (Group ℕ Q K))
    (ok : ∀ g ∈ ls ++ rs, AdmissibleGroup (List.range 3) h g.tree)
    (eq : ∀ z, target K (List.range 3) a b z =
      ((ls ++ rs).map fun g => g.table (List.range 3) z).sum) :
    Fintype.card Q ≤ capacity leftCut ls ∨ Fintype.card Q ≤ capacity rightCut rs := by
  classical
  have left := cut_factorization (List.nodup_range (n := 3)) (left_local a b)
    a (a,a,a) ls (h := h) (fun g hg => ok g (List.mem_append_left _ hg))
  have right := cut_factorization (List.nodup_range (n := 3)) (right_local a b)
    a (a,a,a) rs (h := h) (fun g hg => ok g (List.mem_append_right _ hg))
  apply end_dichotomy left right
  intro i j k l
  have r := eq (triple a b i j k l)
  rw [List.map_append, List.sum_append] at r
  have val : target K (List.range 3) a b (triple a b i j k l) =
      if j = i ∧ l = k then 1 else 0 := by
    simp [target, show List.range 3 = [0,1,2] by decide, wires, triple]
  exact val.symm.trans r

/-- Each occurrence independently selects its cheaper end cut. -/
def cheaper (g : Group ℕ Q K) : ℕ :=
  min (2 ^ g.tree.crossBits leftCut) (2 ^ g.tree.crossBits rightCut)

theorem cheaper_lower (a b : Q) (gs : List (Group ℕ Q K))
    (ok : ∀ g ∈ gs, AdmissibleGroup (List.range 3) h g.tree)
    (eq : ∀ z, target K (List.range 3) a b z =
      (gs.map fun g => g.table (List.range 3) z).sum) :
    Fintype.card Q ≤ (gs.map cheaper).sum := by
  classical
  let side (g : Group ℕ Q K) : Bool :=
    decide ((2 : ℕ) ^ g.tree.crossBits leftCut ≤ 2 ^ g.tree.crossBits rightCut)
  let ls := gs.filter side
  let rs := gs.filter (fun g => !side g)
  have perm : (ls ++ rs).Perm gs := List.filter_append_perm side gs
  have bound := different_cuts a b ls rs (h := h)
    (fun g hg => ok g (perm.mem_iff.mp hg)) (fun z =>
      (eq z).trans (perm.map (fun g => g.table (List.range 3) z)).sum_eq.symm)
  have l : (ls.map cheaper).sum = capacity leftCut ls := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro g hg
    exact min_eq_left (of_decide_eq_true (List.mem_filter.mp hg).2)
  have r : (rs.map cheaper).sum = capacity rightCut rs := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro g hg
    have neg := (List.mem_filter.mp hg).2
    simp [side] at neg
    exact min_eq_right neg.le
  rw [← (perm.map cheaper).sum_eq, List.map_append, List.sum_append, l, r]
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain
