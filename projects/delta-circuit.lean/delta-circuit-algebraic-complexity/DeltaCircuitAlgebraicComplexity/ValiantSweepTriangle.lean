import DeltaCircuitAlgebraicComplexity.ValiantSweepThick

/-! Every choice of compatible cuts faces the same dichotomy. Either
a single pair passes both tests or three simultaneously active terms
break transitivity, with opposite cost comparisons on the shortcut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {d m n t : ℕ} {a b : Q}
  {g : Atom d t → Ports Q d → K} {c : Atom d t → Side}

def LowPair (g : Atom d t → Ports Q d → K) (c : Atom d t → Side) (n : ℕ)
    (i j : Atom d t) := ¬ Expensive (g i * g j) (c i) n

def WrongHigh (g : Atom d t → Ports Q d → K) (c : Atom d t → Side) (n : ℕ)
    (i j : Atom d t) := Expensive (wrongPart (g i * g j)) (c i) n

def Triangle (g : Atom d t → Ports Q d → K) (c : Atom d t → Side) (m n : ℕ) : Prop :=
  (∃ i j, i ≠ j ∧ Expensive (g i * g j) (c i) n ∧ WrongHigh g c n i j) ∨
  ∃ (x : PathWord Q d) (i j k : Atom d t),
    i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    g i (line x) ≠ 0 ∧ g j (line x) ≠ 0 ∧ g k (line x) ≠ 0 ∧
    (∀ u v, g u (line x) ≠ 0 → g v (line x) ≠ 0 →
      Thick (g u * g v) m (readCost n + 1)) ∧
    (∀ u, g u (line x) ≠ 0 →
      ∑ v ∈ nearby univ (LowPair g c n) u, g v (line x) = 0) ∧
    LowPair g c n i j ∧ WrongHigh g c n i j ∧
    LowPair g c n j k ∧ WrongHigh g c n j k ∧
    Expensive (g i * g k) (c i) n ∧ ¬ WrongHigh g c n i k ∧
    (∀ e, Fits i e → Fits k e → (boundary e d).card < m) ∧ JointLabels i k m

theorem triangle (pure : Pure g)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z)
    (ok : ∀ i, Fits i (c i)) (root : ∀ i, c i 0 = true)
    (large : ∀ i, m ≤ (boundary (c i) d).card) (hd : m ≤ d) (pos : 1 ≤ n)
    (few : Fintype.card (Atom d t) ^ 2 * (n+(readCost n+1)) < Fintype.card Q ^ m) :
    Triangle g c m n := by
  let R := LowPair g c n
  have self (i) : R i i := by
    intro high
    have one := pure i _ (ok i)
    exact pos.not_gt (high 1 (one.mul one))
  unfold Triangle
  apply or_iff_not_imp_left.mpr
  intro no
  have other (i j) (miss : ¬ R i j) : ¬ WrongHigh g c n i j := by
    have ne : i ≠ j := fun h => miss (h ▸ self i)
    exact fun high => no ⟨i,j,ne,not_not.mp miss,high⟩
  have cheap (i j) : ¬ Expensive (mixedRow g R i j) (c i) n := by
    by_cases h : R i j
    · rw [mixedRow,ite_eq_left h]
      exact h
    · rw [mixedRow,ite_eq_right h]
      exact other i j h
  obtain ⟨x,good,many⟩ := common_path eq root large cheap hd few
  obtain ⟨i,j,k,hi,hj,hk,ij,jk,ik⟩ := simultaneous eq self x good
  have cost : n+n ≤ readCost n + 1 := by
    have sq : n ≤ n*n := by simpa using Nat.mul_le_mul_right n pos
    have le := Nat.mul_le_mul_right (n*n+n) (pos.trans sq)
    rw [one_mul] at le
    unfold readCost
    omega
  have high (u v) (hu : g u (line x) ≠ 0) (hv : g v (line x) ≠ 0)
      (low : R u v) : WrongHigh g c n u v :=
    full_forces_wrong a (root u) (large u)
      ((Nat.mul_le_mul_right _ cost).trans_lt (many u v hu hv)) low
  have narrow (e) (l : Fits i e) (r : Fits k e) : (boundary e d).card < m := by
    by_contra! wide
    exact other i k ik (wrong_expensive a (root i) (large i) wide
      (common_exchange pure l r) (many i k hi hk))
  have cancel (u) (hu : g u (line x) ≠ 0) :
      ∑ v ∈ nearby univ R u, g v (line x) = 0 := by
    by_contra bad
    apply good
    refine mem_biUnion.mpr ⟨u,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [mixed_diag]
    exact mul_ne_zero hu bad
  exact ⟨x,i,j,k,fun h => ik (h.symm ▸ jk),fun h => ik (h ▸ ij),fun h => ik (h ▸ self i),
    hi,hj,hk,many,cancel,ij,high i j hi hj ij,jk,high j k hj hk jk,
    not_not.mp ik,other i k ik,narrow,joint_small narrow⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
