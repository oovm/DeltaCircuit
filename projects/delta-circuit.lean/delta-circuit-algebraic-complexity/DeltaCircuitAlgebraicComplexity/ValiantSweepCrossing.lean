import DeltaCircuitAlgebraicComplexity.ValiantSweepSupport
import DeltaCircuitAlgebraicComplexity.ValiantFormulaBuckets

/-! Orient each cut away from slot zero. A small realization must use
two surviving cuts with all four intersections nonempty. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Mixed Profile Live
open scoped Classical

variable {J Q K : Type} [Field K] {d m t : ℕ} {a b : Q}

def slots (d : ℕ) (c : Side) := (range (d+1)).filter fun i => c i = false

def Cross (d : ℕ) (c e : Side) : Prop :=
  ∀ u v : Bool, ∃ i ≤ d, c i = u ∧ e i = v

theorem four {c e : Side} (root : c 0 = true) (root' : e 0 = true)
    (le : (slots d c).card ≤ (slots d e).card)
    (outside : ¬ Within d c e) (meet : ¬ Separate d c e) : Cross d c e := by
  unfold Within at outside
  unfold Separate at meet
  push Not at outside meet
  obtain ⟨i,hi,ci,ei⟩ := outside
  obtain ⟨j,hj,cj,ej⟩ := meet
  have diff : ¬ slots d e ⊆ slots d c := by
    intro sub
    have eq := eq_of_subset_of_card_le sub le
    exact ei (mem_filter.mp (show i ∈ slots d e by
      rw [eq]
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),ci⟩)).2
  obtain ⟨k,hk,miss⟩ := not_subset.mp diff
  obtain ⟨mem,ek⟩ := mem_filter.mp hk
  have ck : c k ≠ false := fun h => miss (mem_filter.mpr ⟨mem,h⟩)
  intro u v
  cases u <;> cases v
  · exact ⟨j,hj,cj,by simpa using ej⟩
  · exact ⟨i,hi,ci,by simpa using ei⟩
  · exact ⟨k,Nat.le_of_lt_succ (mem_range.mp mem),by simpa using ck,ek⟩
  · exact ⟨0,Nat.zero_le _,root,root'⟩

theorem oriented (t : ℕ) (long : 2^m < 2*(d+1)) :
    ∃ c : Index d t → Side, Admits d m t c ∧ ∀ i, c i 0 = true := by
  obtain ⟨c,ok⟩ := assignments t long
  let e := fun i k => if c i 0 then c i k else !(c i k)
  refine ⟨e,fun i => ⟨?_,?_⟩,fun i => by cases h : c i 0 <;> simp [e,h]⟩
  · intro l hl
    obtain ⟨b,hb⟩ := (ok i).1 l hl
    exact ⟨if c i 0 then b else !b,fun j hj => by simp only [e,hb j hj]⟩
  · have same : across d (e i) = across d (c i) := by
      cases h : c i 0 <;> simp [e,across,h]
    rw [same]
    exact (ok i).2

variable [Fintype Q]

theorem crossing [Fintype J] {r : J → ℕ} (g : J → Ports Q d → K)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (c : J → Side) (root : ∀ j, c j 0 = true)
    (cost : ∀ j, Separated (fun x y => g j (join (c j) x y)) (r j))
    (large : ∀ j, m ≤ (boundary (c j) d).card)
    (small : (∑ j, r j) < Fintype.card Q ^ m) :
    ∃ i j, i ≠ j ∧ g i ≠ 0 ∧ g j ≠ 0 ∧ Cross d (c i) (c j) := by
  have few := (sum_le_sum_of_subset (f := r) (subset_univ (support g))).trans_lt small
  obtain ⟨i,j,ne,le,outside,meet⟩ := is_overlapping g eq
    (fun i => c i.val) (fun i => (slots d (c i.val)).card)
    (fun i => cost i.val) (fun i => large i.val) few
  exact ⟨i.val,j.val,fun h => ne (Subtype.ext h),(mem_filter.mp i.property).2,
    (mem_filter.mp j.property).2,four (root _) (root _) le outside meet⟩

theorem of_products (rep : ByProducts K (List.range (d+1)) a b t)
    (few : allowance d t < Fintype.card Q ^ m) :
    ∃ g : Index d t → Ports Q d → K,
      (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z) ∧
      (∀ i c, BlockCut.Respects c (design i).blocks →
        Separated (fun x y => g i (join c x y)) (2^(design i).bits)) ∧
      ∀ c, Admits d m t c → (∀ i, c i 0 = true) →
        ∃ i j, i ≠ j ∧ g i ≠ 0 ∧ g j ≠ 0 ∧ Cross d (c i) (c j) := by
  obtain ⟨u,ok,eq⟩ := rep
  let g := fun (i : Index d t) (z : Ports Q d) =>
    ∑ k, u ((stock d t).get i) k (pick (input a b z))
  have sum (z : Ports Q d) : target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z :=
    (eq _).trans (list_sum (stock d t) (fun s => ∑ k, u s k (pick (input a b z))))
  have low (i : Index d t) (c : Side) (h : BlockCut.Respects c (design i).blocks) :
      Separated (fun x y => g i (join c x y)) (2^(design i).bits) := by
    let base : Ports Q d := line (fun _ => a)
    have sep := Separated.sum (F := fun k (x y : Ports Q d) =>
      u ((stock d t).get i) k (pick (input a b (join c x y)))) (fun k =>
        BlockCut.product (read_local a b d c) base base (ok _ k) h)
    rw [Fintype.card_fin,mul_one] at sep
    exact sep
  refine ⟨g,sum,low,fun c hc root => ?_⟩
  exact crossing g sum c root (fun i => low i _ (hc i).1)
    (fun i => by rw [← across_card]; exact (hc i).2)
    ((allowance_le d t).trans_lt few)

theorem formula_cross [DecidableEq Q]
    (small : Formula (entry K (List.range (d+1)) a b) (2^t))
    (long : 2^m < 2*(d+1)) (few : allowance d t < Fintype.card Q ^ m) :
    ∃ (c : Index d t → Side) (g : Index d t → Ports Q d → K),
      Admits d m t c ∧ (∀ i, c i 0 = true) ∧
      (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z) ∧
      (∀ i, Separated (fun x y => g i (join (c i) x y)) (2^(design i).bits)) ∧
      ∃ i j, i ≠ j ∧ g i ≠ 0 ∧ g j ≠ 0 ∧ Cross d (c i) (c j) := by
  obtain ⟨c,hc,root⟩ := oriented t long
  obtain ⟨g,sum,low,all⟩ := of_products (products_of_formula List.nodup_range (by simp) small) few
  exact ⟨c,g,hc,root,sum,fun i => low i _ (hc i).1,all c hc root⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
