import DeltaCircuitAlgebraicComplexity.ValiantReadBlendWords

/-! The paired construction has the target degree and vanishes when any slot is erased. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

variable {K I Q : Type} [Field K] [DecidableEq I]

/-- On a duplicate-free list, these two conditions force every monomial
to use one variable from each listed slot. -/
def Covers (l : List I) (p : MvPolynomial (Var I Q) K) : Prop :=
  p.IsHomogeneous l.length ∧ ∀ i ∈ l, BlockRead.erase i p = 0

namespace Covers
variable {p q : MvPolynomial (Var I Q) K} {l r : List I}

theorem const (a : K) : Covers ([] : List I) (C a : MvPolynomial (Var I Q) K) :=
  ⟨isHomogeneous_C _ a, by simp⟩

theorem zero (l : List I) : Covers l (0 : MvPolynomial (Var I Q) K) :=
  ⟨isHomogeneous_zero _ _ _, fun _ _ => map_zero _⟩

theorem edge (i : I) (x : Q × Q) : Covers [i] (X (i,x) : MvPolynomial (Var I Q) K) := by
  refine ⟨isHomogeneous_X _ _, ?_⟩
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  simp [BlockRead.erase,WeightFilter.scale]

theorem add (h : Covers l p) (g : Covers l q) : Covers l (p+q) :=
  ⟨h.1.add g.1,fun i hi => by
    rw [BlockRead.erase,map_add]
    exact (congrArg₂ (· + ·) (h.2 i hi) (g.2 i hi)).trans (add_zero _)⟩

theorem sub (h : Covers l p) (g : Covers l q) : Covers l (p-q) :=
  ⟨h.1.sub g.1,fun i hi => by
    rw [BlockRead.erase,map_sub]
    exact (congrArg₂ (· - ·) (h.2 i hi) (g.2 i hi)).trans (sub_zero _)⟩

theorem mul (h : Covers l p) (g : Covers r q) : Covers (l ++ r) (p*q) := by
  refine ⟨by rw [List.length_append]; exact h.1.mul g.1,fun i hi => ?_⟩
  rw [BlockRead.erase,map_mul]
  change BlockRead.erase i p * BlockRead.erase i q = 0
  rcases List.mem_append.mp hi with e|e
  · rw [h.2 i e,zero_mul]
  · rw [g.2 i e,mul_zero]

theorem mul_rev (h : Covers l p) (g : Covers r q) : Covers (r ++ l) (p*q) := by
  rw [mul_comm]
  exact g.mul h

theorem sum {A : Type} {s : Finset A} {f : A → MvPolynomial (Var I Q) K}
    (h : ∀ x ∈ s, Covers l (f x)) : Covers l (∑ x ∈ s, f x) := by
  refine ⟨by apply IsHomogeneous.sum; exact fun x hx => (h x hx).1,fun i hi => ?_⟩
  rw [BlockRead.erase,map_sum]
  exact sum_eq_zero (fun x hx => (h x hx).2 i hi)
end Covers

variable [DecidableEq Q] [Fintype Q]

theorem cover_entry (K : Type) [Field K] (l : List I) (a b : Q) :
    Covers l (entry K l a b) := ⟨homogeneous K l a b,erase_entry K l a b⟩

theorem cover_fallback (K : Type) [Field K] (l : List I) (v w a b : Q) :
    Covers l (fallback K l v w a b) := by
  have edges : Covers l (allEdges K (Q := Q) l) := by
    unfold allEdges
    induction l with
    | nil => simpa [rectangle] using (Covers.const (I := I) (Q := Q) (1 : K))
    | cons i l ih =>
      rw [rectangle]
      exact (Covers.sum (s := (univ : Finset (Q × Q))) (fun x _ => Covers.edge i x)).mul ih
  have loop : Covers l (loops K l v w) := by
    clear edges
    induction l generalizing v w with
    | nil => simpa [loops] using (Covers.const (I := I) (Q := Q) (1 : K))
    | cons i l ih =>
      rw [loops]
      exact (Covers.edge i (v,v)).mul (ih w v)
  exact edges.add ((Covers.const _).mul loop)

theorem cover_blend (K : Type) [Field K] (l : List I) (k : ℕ) (v w a b : Q) :
    Covers l (blend K l k v w a b) := by
  induction l using List.twoStepInduction generalizing k b with
  | nil => rw [blend]; exact cover_entry ..
  | singleton i => rw [blend]; exact cover_entry ..
  | cons_cons i j l ih _ =>
    cases k with
    | zero => rw [blend]; exact cover_fallback ..
    | succ k =>
      have ref : Covers [i,j] (mark K i j v w) :=
        (Covers.edge i (v,v)).mul (Covers.edge j (w,w))
      rw [blend]
      refine (ref.mul (ih (k+1) b)).add (Covers.sum ?_)
      intro x _
      refine (ih k x).mul_rev ((cover_entry K [i,j] x b).sub ?_)
      split
      · exact ref
      · exact Covers.zero _

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
