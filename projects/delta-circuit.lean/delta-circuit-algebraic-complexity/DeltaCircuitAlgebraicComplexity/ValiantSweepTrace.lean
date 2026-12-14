import DeltaCircuitAlgebraicComplexity.ValiantSweepSkeleton

/-! A boundary word records only the endpoints on one side of a cut.
Testing a fixed word costs one product on every measuring cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K : Type} [Field K] {d m : ℕ} {e : Side}

def stamp (a : Q) (e : Side) (b : Bool) (z : Ports Q d) : PathWord Q d :=
  fun i => if e i.val = e (i.val+1) then a else if e i.val = b then z.1 i else z.2 i

theorem stamp_match (a : Q) (x y : Ports Q d) (ok : ¬ Off (join e x y)) :
    stamp a e false x = stamp a e true y := by
  have eq : (join e x y).1 = (join e x y).2 := not_not.mp ok
  funext i
  have here := congrFun eq i
  cases l : e i.val <;> cases r : e (i.val+1) <;>
    simp [stamp,join,l,r] at here ⊢ <;> first | exact here | exact here.symm

theorem stamp_split (a : Q) (c e : Side) (b : Bool) (x y : Ports Q d) (t : PathWord Q d) :
    stamp a e b (join c x y) = t ↔
      stamp a e b (join c x (line t)) = t ∧ stamp a e b (join c (line t) y) = t := by
  simp only [funext_iff,← forall_and]
  apply forall_congr'
  intro i
  simp only [stamp,join,line]
  split
  · simp
  · split
    · cases h : c i.val <;> simp
    · cases h : c (i.val+1) <;> simp

def exclude (K : Type) [Field K] (a : Q) (e : Side) (b : Bool)
    (T : Finset (PathWord Q d)) (z : Ports Q d) : K :=
  if stamp a e b z ∈ T then 0 else 1

theorem exclude_cost (K : Type) [Field K] (a : Q) (c e : Side) (b : Bool)
    (T : Finset (PathWord Q d)) :
    Separated (fun x y => exclude K a e b T (join c x y)) (1+T.card) := by
  let u := fun t (x : Ports Q d) =>
    if stamp a e b (join c x (line t)) = t then (-1 : K) else 0
  let v := fun t (y : Ports Q d) =>
    if stamp a e b (join c (line t) y) = t then (1 : K) else 0
  have val (x y : Ports Q d) (t) : u t x * v t y =
      if stamp a e b (join c x y) = t then -1 else 0 := by
    by_cases l : stamp a e b (join c x (line t)) = t <;>
      by_cases r : stamp a e b (join c (line t) y) = t <;>
      simp [u,v,stamp_split a c e b x y t,l,r]
  have eq : (fun x y => exclude K a e b T (join c x y)) =
      fun x y => (1 : K) + ∑ t : ↥T, u t.val x * v t.val y := by
    funext x y
    rw [sum_coe_sort T (fun t => u t x * v t y)]
    simp only [val,sum_ite_eq,exclude]
    split <;> simp
  have one : Separated (fun _ _ : Ports Q d => (1 : K)) 1 :=
    by simpa using Separated.single (fun _ : Ports Q d => (1 : K)) (fun _ : Ports Q d => (1 : K))
  have sum := Separated.sum (F := fun t : ↥T => fun x y => u t.val x * v t.val y)
    (fun t => Separated.single (u t.val) (v t.val))
  rw [Fintype.card_coe,mul_one] at sum
  rw [eq]
  exact one.add sum

variable [Fintype Q]

theorem stamped_count (a : Q) (b : Bool) (T : Finset (PathWord Q d))
    (wide : m ≤ (boundary e d).card) :
    (univ.filter fun x : PathWord Q d => stamp a e b (line x) ∈ T).card ≤
      T.card * Fintype.card Q ^ (d-m) := by
  let _ : Nonempty Q := ⟨a⟩
  apply le_trans _ (card_biUnion_le_card_mul T (fun t => fixedAt t (across d e)) _
    (fun t _ => (fixed_card _ _).trans (Nat.pow_le_pow_right Fintype.card_pos
      (Nat.sub_le_sub_left (by rw [across_card]; exact wide) d))))
  apply card_le_card
  intro x hx
  refine mem_biUnion.mpr ⟨_,(mem_filter.mp hx).2,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro i hi
  simp [stamp,line,(mem_filter.mp hi).2]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
