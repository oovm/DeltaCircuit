import DeltaCircuitAlgebraicComplexity.ValiantSweepSharedFactor

/-! The same pair must be expensive in both tests. If not, neighbourhood
cancellation gives a failure of transitivity on a thick triple. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype J] [Fintype Q] {a b : Q} {d m n l t : ℕ}

def tripleBudget (G n l : ℕ) := G^2*n + G^3*l

theorem thick_break {g : J → Ports Q d → K} {c : J → Side} {R : J → J → Prop}
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (root : ∀ i, c i 0 = true) (large : ∀ i, m ≤ (boundary (c i) d).card)
    (self : ∀ i, R i i) (cheap : ∀ i j, ¬ Expensive (mixedRow g R i j) (c i) n)
    (hd : m ≤ d) (few : tripleBudget (Fintype.card J) n l < Fintype.card Q ^ m) :
    ∃ i j k, R i j ∧ R j k ∧ ¬ R i k ∧ Thick (g i * g j * g k) m l := by
  let F := fun p : (J × J) × J => g p.1.1 * g p.1.2 * g p.2
  let E := fun p => if Thick (F p) m l then ∅ else live line (F p)
  have small (p) (_ : p ∈ univ) : (E p).card ≤ l * Fintype.card Q ^ (d-m) := by
    unfold E
    split
    · simp
    next h => exact le_of_not_gt h
  have cnt := card_biUnion_le_card_mul univ E _ small
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,← sq,← pow_succ,← mul_assoc] at cnt
  let A := exceptions g R ∪ univ.biUnion E
  have size : A.card < (univ : Finset (PathWord Q d)).card := by
    apply lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add (exceptions_bound eq root large cheap) cnt))
    let _ : Nonempty Q := ⟨a⟩
    have gap := Nat.mul_lt_mul_of_pos_right few (pow_pos (Fintype.card_pos (α := Q)) (d-m))
    rw [← pow_add,Nat.add_sub_of_le hd,tripleBudget,add_mul] at gap
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    exact gap
  obtain ⟨x,_,out⟩ := not_subset.mp (fun h => size.not_ge (card_le_card h))
  obtain ⟨i,j,k,hi,hj,hk,ij,jk,ik⟩ := simultaneous eq self x (fun h => out (mem_union_left _ h))
  refine ⟨i,j,k,ij,jk,ik,?_⟩
  by_contra thin
  apply out
  apply mem_union_right
  refine mem_biUnion.mpr ⟨((i,j),k),mem_univ _,?_⟩
  simp only [E,F,ite_eq_right thin]
  exact mem_filter.mpr ⟨mem_univ _,mul_ne_zero (mul_ne_zero hi hj) hk⟩

variable {g : Atom d t → Ports Q d → K} {c : Atom d t → Side}

def PairHigh (g : Atom d t → Ports Q d → K) (n : ℕ) (i j : Atom d t) (e : Side) :=
  Expensive (g i * g j) e n ∧ Expensive (wrongPart (g i * g j)) e n

theorem same_pair (pure : Pure g)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (ok : WideAt d m t c) (hd : m ≤ d) (pos : 1 ≤ n)
    (few : tripleBudget (Fintype.card (Atom d t)) n (twoCost (n*n) (n*n)) < Fintype.card Q ^ m) :
    ∃ i j, i ≠ j ∧ PairHigh g n i j (c i) := by
  by_contra no
  let R := LowPair g c n
  have one (i) := pure i _ (ok i).1
  have self (i) : R i i := fun high => pos.not_gt (high 1 ((one i).mul (one i)))
  have other (i j) (miss : ¬ R i j) : ¬ WrongHigh g c n i j := by
    have ne : i ≠ j := fun h => miss (h ▸ self i)
    exact fun high => no ⟨i,j,ne,not_not.mp miss,high⟩
  have cheap (i j) : ¬ Expensive (mixedRow g R i j) (c i) n := by
    by_cases h : R i j
    · rw [mixedRow,ite_eq_left h]
      exact h
    · rw [mixedRow,ite_eq_right h]
      exact other i j h
  have root (i) := (ok i).2.1
  have large (i) := (ok i).2.2
  obtain ⟨i,j,k,ij,jk,ik,many⟩ := thick_break eq root large self cheap hd few
  have rev : R j i := by
    by_contra miss
    have le : n ≤ n*n := by simpa using Nat.mul_le_mul_right n pos
    have sub : live line (g i * g j * g k) ⊆ live line (g i * g j) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,left_ne_zero_of_mul (mem_filter.mp hx).2⟩
    have both : Thick (g i * g j) m (twoCost n n) :=
      lt_of_lt_of_le ((Nat.mul_le_mul_right _ (twoCost_mono le le)).trans_lt many) (card_le_card sub)
    have wrong := across_forces_wrong a (root j) (large j) (large i) both ij
    rw [mul_comm (g i) (g j)] at wrong
    exact other j i miss wrong
  exact triple_conflict a (root i) (large i) (large j) (one i) (one j) ij rev jk (other i k ik) many

def FixedSource (g : Atom d t → Ports Q d → K) (m n : ℕ) : Prop :=
  ∃ i, ∀ e, Fits i e → e 0 = true → m ≤ (boundary e d).card →
    ∃ j, i ≠ j ∧ PairHigh g n i j e

theorem fixed_source (pure : Pure g)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (hd : m ≤ d) (pos : 1 ≤ n)
    (few : tripleBudget (Fintype.card (Atom d t)) n (twoCost (n*n) (n*n)) < Fintype.card Q ^ m) :
    FixedSource g m n := by
  by_contra no
  unfold FixedSource at no
  push Not at no
  choose c fits root large miss using no
  obtain ⟨i,j,ne,high⟩ := same_pair pure eq (c := c)
    (fun i => ⟨fits i,root i,large i⟩) hd pos few
  exact miss i j ne high

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
