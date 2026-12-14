import DeltaCircuitAlgebraicComplexity.ValiantFamily
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Finset.NatAntidiagonal

/-!
A common low-degree coefficient table may be answered by a polynomial of
arbitrarily high degree. Extract all requested components in a single run.
The right argument of each branching multiplication remains an atom.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial Finset

variable {σ K : Type} [Field K] {m : Mode} {p q : MvPolynomial σ K}

theorem Atom.component (h : Atom p) (i : ℕ) : Atom (homogeneousComponent i p) := by
  have zero : Atom (0 : MvPolynomial σ K) := .inl ⟨0, by simp⟩
  rcases h with ⟨c, rfl⟩ | ⟨x, rfl⟩
  · rw [homogeneousComponent_of_mem (isHomogeneous_C σ c)]
    split
    · exact .inl ⟨c, rfl⟩
    · exact zero
  · rw [homogeneousComponent_of_mem (isHomogeneous_X K x)]
    split
    · exact .inr ⟨x, rfl⟩
    · exact zero

namespace LowDegree

theorem product (p q : MvPolynomial σ K) (n : ℕ) :
    homogeneousComponent n (p*q) = ∑ ij ∈ antidiagonal n,
      homogeneousComponent ij.1 p * homogeneousComponent ij.2 q := by
  classical
  ext1 d
  rw [coeff_homogeneousComponent, coeff_mul, coeff_sum]
  simp_rw [coeff_mul, coeff_homogeneousComponent]
  rw [Finset.sum_comm]
  by_cases hd : d.degree = n
  case neg =>
    rw [ite_eq_right_iff.mpr (fun h => (hd h).elim)]
    symm
    apply Finset.sum_eq_zero
    intro z hz
    apply Finset.sum_eq_zero
    intro x hx
    by_cases h : z.1.degree = x.1
    · have hn : z.2.degree ≠ x.2 := by
        intro e
        apply hd
        rw [← mem_antidiagonal.mp hz, map_add, h, e, mem_antidiagonal.mp hx]
      simp [hn]
    · simp [h]
  rw [ite_eq_left_iff.mpr (fun h => (h hd).elim)]
  apply Finset.sum_congr rfl
  intro z hz
  have eq : z.1.degree + z.2.degree = d.degree := by
    rw [← map_add, mem_antidiagonal.mp hz]
  rw [Finset.sum_eq_single_of_mem (z.1.degree, z.2.degree)
    (mem_antidiagonal.mpr (eq.trans hd))]
  · simp
  · intro x _ ne
    by_cases h : z.1.degree = x.1
    · have hn : z.2.degree ≠ x.2 := fun e => ne (Prod.ext h.symm e.symm)
      simp [hn]
    · simp [h]


private abbrev Program (m : Mode) (S : Pool σ K) (b : ℕ) :=
  Budget.Run (Step m) {p | Atom p} S b

/-- Build from any extension of the same pool, retaining every old value. -/
private def Can (m : Mode) (S : Pool σ K) (p : MvPolynomial σ K) (r : ℕ) : Prop :=
  ∀ {T b}, Program m T b → S ⊆ T →
    ∃ U j, Program m U j ∧ T ⊆ U ∧ p ∈ U ∧ j ≤ b+r

variable {S : Pool σ K} {b r t : ℕ}

private theorem available (run : Program m S b) (hp : Atom p) : p ∈ S := by
  induction run with
  | initial => exact hp
  | extend _ e ih => cases e <;> exact Set.mem_insert_of_mem _ ih

private theorem Can.weaken (h : Can m S p r) (le : r ≤ t) : Can m S p t := by
  intro T n run st
  obtain ⟨U, j, ru, tu, hu, hj⟩ := h run st
  exact ⟨U, j, ru, tu, hu, by omega⟩

private theorem Can.sum {ι : Type} (A : Finset ι) (f : ι → MvPolynomial σ K)
    (h : ∀ i ∈ A, Can m S (f i) r) : Can m S (∑ i ∈ A, f i) (A.card * (r+1)) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro T n run _
    rw [sum_empty]
    exact ⟨T, n, run, le_rfl, available run (.inl ⟨0, by simp⟩), by omega⟩
  | @insert i A hi ih =>
    intro T n run st
    obtain ⟨U, u, ru, tu, hu, cu⟩ := h i (mem_insert_self ..) run st
    obtain ⟨V, v, rv, uv, hv, cv⟩ :=
      ih (fun j hj => h j (mem_insert_of_mem hj)) ru (st.trans tu)
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul]
    exact ⟨_, _, rv.extend (.add (uv hu) hv),
      (tu.trans uv).trans (Set.subset_insert ..), Set.mem_insert .., by omega⟩

private theorem together (run : Program m S b) (A : Finset ℕ) (f : ℕ → MvPolynomial σ K)
    (h : ∀ i ∈ A, Can m S (f i) r) :
    ∃ U j, Program m U j ∧ S ⊆ U ∧ (∀ i ∈ A, f i ∈ U) ∧ j ≤ b + A.card*r := by
  induction A using Finset.induction_on with
  | empty => exact ⟨S, b, run, le_rfl, by simp, by omega⟩
  | @insert i A hi ih =>
    obtain ⟨T, n, rt, st, ht, ct⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨U, u, ru, tu, hu, cu⟩ := h i (mem_insert_self ..) rt st
    rw [card_insert_of_notMem hi, Nat.succ_mul]
    refine ⟨U, u, ru, st.trans tu, ?_, by omega⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hu
    · exact tu (ht j hj)

private theorem gate {T U : Pool σ K} {D c : ℕ} (e : Step m S c T)
    (prev : ∀ p ∈ S, ∀ i ≤ D, homogeneousComponent i p ∈ U)
    (run : Program m U b) :
    ∃ V j, Program m V j ∧ (∀ p ∈ T, ∀ i ≤ D, homogeneousComponent i p ∈ V) ∧
      j ≤ b + c * ((D+1) * ((D+1)*2)) := by
  have build {x : MvPolynomial σ K}
      (h : ∀ i ≤ D, Can m U (homogeneousComponent i x) ((D+1)*2)) :
      ∃ V j, Program m V j ∧
        (∀ p ∈ insert x S, ∀ i ≤ D, homogeneousComponent i p ∈ V) ∧
        j ≤ b + 1 * ((D+1) * ((D+1)*2)) := by
    obtain ⟨V, j, rv, uv, hv, cv⟩ := together run (range (D+1))
      (fun i => homogeneousComponent i x) (fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi)))
    rw [card_range] at cv
    refine ⟨V, j, rv, ?_, by simpa using cv⟩
    intro p hp i hi
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact hv _ (mem_range.mpr (by omega))
    · exact uv (prev _ hp i hi)
  cases e with
  | add a z =>
    apply build
    intro i hi V v rv uv
    rw [map_add]
    exact ⟨_, _, rv.extend (.add (uv (prev _ a i hi)) (uv (prev _ z i hi))),
      Set.subset_insert .., Set.mem_insert .., by omega⟩
  | sub a z =>
    apply build
    intro i hi V v rv uv
    rw [map_sub]
    exact ⟨_, _, rv.extend (.sub (uv (prev _ a i hi)) (uv (prev _ z i hi))),
      Set.subset_insert .., Set.mem_insert .., by omega⟩
  | @mul p q a z ok =>
    apply build
    intro i hi
    rw [product]
    refine Can.weaken (Can.sum (r := 1) (antidiagonal i)
      (fun ij => homogeneousComponent ij.1 p * homogeneousComponent ij.2 q) ?_)
      (by rw [Finset.Nat.card_antidiagonal]; omega)
    intro ij hij V v rv uv
    have eq := mem_antidiagonal.mp hij
    have hp := uv (prev _ a ij.1 (by omega))
    have hq := uv (prev _ z ij.2 (by omega))
    exact ⟨_, _, rv.extend (.mul hp hq (ok.imp_right (fun h => h.component ij.2))),
      Set.subset_insert .., Set.mem_insert .., le_rfl⟩

/-- One shared run extracts all components, even when large intermediate
degrees disappear by cancellation. -/
theorem simultaneous {s D : ℕ} (h : Computes m p s) :
    ∃ U j, Budget.Run (Step m) {p : MvPolynomial σ K | Atom p} U j ∧
      (∀ i ≤ D, homogeneousComponent i p ∈ U) ∧ j ≤ s * ((D+1) * ((D+1)*2)) := by
  obtain ⟨S, b, run, out, le⟩ := h
  suffices ∃ U j, Program m U j ∧ (∀ x ∈ S, ∀ i ≤ D, homogeneousComponent i x ∈ U) ∧
      j ≤ b * ((D+1) * ((D+1)*2)) by
    obtain ⟨U, j, ru, all, cost⟩ := this
    exact ⟨U, j, ru, all _ out, cost.trans (Nat.mul_le_mul_right _ le)⟩
  clear out le
  induction run with
  | initial => exact ⟨_, _, .initial, fun _ hx i _ => Atom.component hx i, by simp⟩
  | extend _ e ih =>
    obtain ⟨U, u, ru, all, cost⟩ := ih
    obtain ⟨V, v, rv, hv, cv⟩ := gate e all ru
    rw [Nat.add_mul]
    exact ⟨V, v, rv, hv, cv.trans (Nat.add_le_add_right cost _)⟩

/-- The tests use only the target degree, independent of the candidate or its budget. -/
def Matches (p q : MvPolynomial σ K) : Prop :=
  ∀ d : σ →₀ ℕ, d.degree ≤ p.totalDegree → q.coeff d = p.coeff d

theorem Matches.recover {s : ℕ} (agree : Matches p q) (h : Computes m q s) :
    Computes m p (s * ((p.totalDegree+1) * ((p.totalDegree+1)*2)) + (p.totalDegree+1)) := by
  obtain ⟨U, u, ru, hu, cu⟩ := simultaneous (D := p.totalDegree) h
  have keep (i) (hi : i ≤ p.totalDegree) : homogeneousComponent i p ∈ U := by
    have eq : homogeneousComponent i p = homogeneousComponent i q := by
      ext1 d
      rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
      split
      · next hd => exact (agree d (hd.trans_le hi)).symm
      · rfl
    exact eq ▸ hu i hi
  have build : Can m U (∑ i ∈ range (p.totalDegree+1), homogeneousComponent i p)
      ((range (p.totalDegree+1)).card * (0+1)) := Can.sum (r := 0) (range (p.totalDegree+1))
    (fun i => homogeneousComponent i p) (by
      intro i hi V v rv uv
      exact ⟨V, v, rv, le_rfl, uv (keep i (Nat.le_of_lt_succ (mem_range.mp hi))), le_rfl⟩)
  rw [sum_homogeneousComponent, card_range, Nat.mul_one] at build
  obtain ⟨V, j, rv, _, hv, cv⟩ := build ru le_rfl
  exact ⟨V, j, rv, hv, by omega⟩

end LowDegree
end DeltaCircuit.AlgebraicComplexity.Valiant
