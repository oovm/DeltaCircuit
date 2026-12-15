import DeltaCircuitAlgebraicComplexity.ValiantSweepWindowPower

/-! Native directions need only agree, up to transposition, on the
observed edges. A batch is charged after its native terms are added. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W K I : Type} [Field K] {d b n : ℕ} {S : Finset (Fin d)}
  {c e : Side} {F H : Ports W d → K}

def Aligned (S : Finset (Fin d)) (c e : Side) : Prop :=
  S ⊆ across d c ∧ S ⊆ across d e ∧
  ∃ flip : Bool, ∀ i ∈ S, e i.val = if flip then !c i.val else c i.val

theorem align_window (ok : Aligned S c e) (F : Ports W d → K) :
    window S c F = window S e F ∨ window S c F = Function.swap (window S e F) := by
  obtain ⟨hc,he,b,agree⟩ := ok
  have glue (x y : PathWord W d) (same : outsideWord S x = outsideWord S y) :
      join c (line x) (line y) =
        join e (line (if b then y else x)) (line (if b then x else y)) := by
    have both (i : Fin d) :
        (if c i.val then y i else x i) =
          (if e i.val then (if b then x else y) i else (if b then y else x) i) ∧
        (if c (i.val+1) then y i else x i) =
          (if e (i.val+1) then (if b then x else y) i else (if b then y else x) i) := by
      by_cases hi : i ∈ S
      · have l := (mem_filter.mp (hc hi)).2
        have r := (mem_filter.mp (he hi)).2
        have h := agree i hi
        cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> grind
      · have h : x i = y i := congrFun same ⟨i,hi⟩
        cases b <;> simp [h]
    exact Prod.ext (funext fun i => (both i).1) (funext fun i => (both i).2)
  cases b
  · left
    funext x y
    by_cases h : outsideWord S x = outsideWord S y
    · simp only [window,ite_eq_left h,glue x y h,Bool.false_eq_true,ite_false]
    · simp [window,h]
  · right
    funext x y
    by_cases h : outsideWord S x = outsideWord S y
    · simp only [Function.swap,window,ite_eq_left h,ite_eq_left h.symm,glue x y h,ite_true]
    · simp [Function.swap,window,h,Ne.symm h]

theorem aligned_half (c e : Side) (B : Finset (Fin d)) (sub : B ⊆ across d c)
    (other : B ⊆ across d e) (size : 2*n ≤ B.card) :
    ∃ S ⊆ B, S.card = n ∧ Aligned S c e := by
  have split := card_filter_add_card_filter_not (s := B) (fun i => e i.val = c i.val)
  by_cases high : n ≤ (B.filter fun i => e i.val = c i.val).card
  · obtain ⟨S,h,sz⟩ := exists_subset_card_eq high
    have inc := h.trans (filter_subset _ _)
    exact ⟨S,inc,sz,inc.trans sub,inc.trans other,false,fun i hi => (mem_filter.mp (h hi)).2⟩
  · have le : n ≤ (B.filter fun i => ¬ e i.val = c i.val).card := by omega
    obtain ⟨S,h,sz⟩ := exists_subset_card_eq le
    have inc := h.trans (filter_subset _ _)
    refine ⟨S,inc,sz,inc.trans sub,inc.trans other,true,fun i hi => ?_⟩
    have ne := (mem_filter.mp (h hi)).2
    cases a : e i.val <;> cases b : c i.val <;> simp [a,b] at ne ⊢

variable [Fintype W]

theorem aligned_low (ok : Aligned S c e) (low : Readable e b F) : WindowLow S c b F := by
  obtain ⟨r,le,h⟩ := window_cost S low
  refine ⟨r,le,?_⟩
  rcases align_window ok F with same | swap
  · rwa [same]
  · rw [swap]
    exact pull_swap h id id

theorem WindowLow.sub (first : WindowLow S c b F) (second : WindowLow S c n H) :
    WindowLow S c (b+n) (fun z => F z - H z) := by
  obtain ⟨r,lr,cr⟩ := first
  obtain ⟨t,lt,ct⟩ := second
  have same : window S c (fun z => F z - H z) + window S c H = window S c F := by
    funext x y
    unfold window
    simp only [Pi.add_apply]
    split <;> simp
  refine ⟨r+t,by rw [mul_add]; exact Nat.add_le_add lr lt,table_difference ?_ ct⟩
  rwa [same]

theorem WindowLow.sum (A : Finset I) {g : I → Ports W d → K}
    (h : ∀ i ∈ A, WindowLow S c b (g i)) :
    WindowLow S c (A.card*b) (subtotal g A) := by
  choose! r le cost using h
  have cap := sum_le_card_nsmul A r (Fintype.card W^(d-S.card)*b) le
  rw [smul_eq_mul,mul_left_comm] at cap
  refine ⟨_,cap,?_⟩
  have eq : window S c (subtotal g A) = fun x y => ∑ i ∈ A, window S c (g i) x y := by
    funext x y
    by_cases same : outsideWord S x = outsideWord S y <;> simp [window,same,subtotal]
  rw [eq]
  exact separated_batch A cost

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
