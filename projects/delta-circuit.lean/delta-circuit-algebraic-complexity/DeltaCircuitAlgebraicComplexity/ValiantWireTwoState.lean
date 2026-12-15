import DeltaCircuitAlgebraicComplexity.ValiantWirePolarity

/-! One original product can exhibit a strict rank rise on every
nonempty straightening with exactly the same two states. This example
tests the individual rank inequalities, not equality reconstruction. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.TwoState
open Finset Matrix
open scoped Classical

variable {E K : Type} [Fintype E] [Field K] {w : ℕ}
  {c : Ends E Bool} {r : E} {J : Finset E}

def common (K : Type) [Field K] (c : Ends E Bool) (r : E)
    (b : Bool ↪ Fin w) (z : Input E w) : K :=
  ∑ t, if z.1 r = b t ∧ ∀ e ∈ backwards c, z.2 e = b t then 1 else 0

def constInput (b : Bool ↪ Fin w) (t : Bool) : Input E w :=
  (fun _ => b t,fun _ => b t)

theorem splice_value (root : c.1 r = false) (sub : J ⊆ backwards c)
    (b : Bool ↪ Fin w) (x y : Input E w) :
    common K c r b (splice (straight c J) x y) =
      ∑ t, (if x.1 r = b t ∧ ∀ e ∈ backwards c, e ∉ J → x.2 e = b t then 1 else 0) *
        (if ∀ e ∈ J, y.2 e = b t then 1 else 0) := by
  have out : r ∉ J := fun h => Bool.false_ne_true (root.symm.trans (mem_filter.mp (sub h)).2.1)
  have first : (splice (straight c J) x y).1 r = x.1 r := by
    simp [splice,straight,orient,out,root]
  have snd (e : E) (he : e ∈ backwards c) :
      (splice (straight c J) x y).2 e = if e ∈ J then y.2 e else x.2 e := by
    obtain ⟨l,q⟩ := (mem_filter.mp he).2
    by_cases h : e ∈ J <;> simp [splice,straight,orient,h,l,q]
  apply sum_congr rfl
  intro t _
  have iff : ((splice (straight c J) x y).1 r = b t ∧
      ∀ e ∈ backwards c, (splice (straight c J) x y).2 e = b t) ↔
      (x.1 r = b t ∧ ∀ e ∈ backwards c, e ∉ J → x.2 e = b t) ∧ ∀ e ∈ J, y.2 e = b t := by
    rw [first]
    constructor
    · rintro ⟨hr,h⟩
      exact ⟨⟨hr,fun e he ne => by simpa only [snd e he,ite_eq_right ne] using h e he⟩,
        fun e he => by simpa only [snd e (sub he),ite_eq_left he] using h e (sub he)⟩
    · rintro ⟨⟨hr,left⟩,right⟩
      refine ⟨hr,fun e he => ?_⟩
      rw [snd e he]
      split
      next yes => exact right e yes
      next no => exact left e he no
  simp only [iff]
  split_ifs <;> simp_all only [false_and,and_false,and_self,not_false_eq_true,mul_zero,mul_one] <;> tauto

theorem sharp (K : Type) [Field K] (root : c.1 r = false)
    (b : Bool ↪ Fin w) (ne : J.Nonempty) (sub : J ⊆ backwards c) :
    cutRank (straight c J) (common K c r b) = 2 := by
  apply le_antisymm
  · apply cutRank_le
    exact ⟨Bool,inferInstance,
      fun t x => if x.1 r = b t ∧ ∀ e ∈ backwards c, e ∉ J → x.2 e = b t then 1 else 0,
      fun t y => if ∀ e ∈ J, y.2 e = b t then 1 else 0,by simp,splice_value root sub b⟩
  · let A := Matrix.of fun x y => common K c r b (splice (straight c J) x y)
    have diag : A.submatrix (constInput b) (constInput b) = 1 := by
      ext s t
      change common K c r b (splice (straight c J) (constInput b s) (constInput b t)) = _
      rw [splice_value root sub b,Matrix.one_apply]
      have rhs (k : Bool) : (∀ e ∈ J, (constInput b t).2 e = b k) ↔ t = k := by
        obtain ⟨e,he⟩ := ne
        exact ⟨fun h => b.injective (h e he),fun h _ _ => congrArg b h⟩
      rw [sum_eq_single t]
      · by_cases eq : s = t
        · subst s; simp [constInput]
        · simp [constInput,b.injective.eq_iff,eq]
      · intro k _ diff
        rw [ite_eq_right (mt (rhs k).mp (Ne.symm diff)),mul_zero]
      · simp
    have le := Matrix.rank_submatrix_le A (constInput b) (constInput b)
    rw [diag,Matrix.rank_one,Fintype.card_bool] at le
    exact le

theorem original (K : Type) [Field K] (root : c.1 r = false)
    (b : Bool ↪ Fin w) : cutRank c (common K c r b) = 1 := by
  have row (x y : Input E w) : common K c r b (splice c x y) = common K c r b x := by
    simpa [straight,orient,common] using
      (splice_value (K := K) root (empty_subset (backwards c)) b x y)
  apply le_antisymm
  · apply cutRank_le
    exact ⟨Unit,inferInstance,fun _ => common K c r b,fun _ _ => 1,by simp,
      fun x y => by simp [row]⟩
  · let A := Matrix.of fun x y => common K c r b (splice c x y)
    let X : Unit → Input E w := fun _ => constInput b false
    have diag : A.submatrix X X = 1 := by
      ext s t
      change common K c r b (splice c (X s) (X t)) = _
      rw [row]
      cases s; cases t
      unfold common
      rw [Fintype.sum_bool]
      simp [X,constInput,b.injective.eq_iff]
    have le := Matrix.rank_submatrix_le A X X
    rw [diag,Matrix.rank_one,Fintype.card_unit] at le
    exact le

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.TwoState
