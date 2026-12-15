import DeltaCircuitAlgebraicComplexity.ValiantSweepPackedRead

/-! Charge the support of a diagonal sum even when it is neither a unit
table nor nonzero everywhere. All terms are tested on the same inputs. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live EdgeProbe
open scoped Classical

variable {X R J Q W K : Type} [Field K] [Fintype X] [Fintype R] [Fintype Q]
  [Fintype J] {d : ℕ} {g : R → Cut} {f : J → Ports W d → K}
  {r : J → ℕ} {c : J → Side}

theorem diagonal_budget {M : J → X → X → K} {n : J → ℕ}
    (cost : ∀ i, ∃ t, t ≤ n i ∧ Separated (M i) t)
    (off : ∀ x y, x ≠ y → ∑ i, M i x y = 0) :
    (Live.diagonal (fun x y => ∑ i, M i x y)).card ≤ ∑ i, n i := by
  choose t le h using cost
  have sep (S : Finset J) : Separated (fun x y => ∑ i ∈ S, M i x y) (∑ i ∈ S, t i) := by
    induction S using Finset.induction_on with
    | empty => simpa using (Separated.zero (X := X) (Y := X) (K := K))
    | @insert j s hj ih =>
      simpa only [sum_insert hj] using (h j).add ih
  let D := Live.diagonal (fun x y => ∑ i, M i x y)
  have thin (x : X) (_ : x ∈ D) : (visible (fun x y => ∑ i, M i x y) D x).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    have eq (u : X) (hu : u ∈ visible (fun x y => ∑ i, M i x y) D x) : x = u := by
      by_contra ne
      exact (mem_filter.mp hu).2 (off x u ne)
    exact (eq y hy).symm.trans (eq z hz)
  have bound := small_rows (sep univ) D (Subset.refl _) thin
  rw [mul_one] at bound
  exact bound.trans (sum_le_sum fun i _ => le i)

theorem packed_support {enc : ℕ → (R → Q) → W} (faith : Faithful d g enc) (u : Q)
    (cost : ∀ i, Readable (c i) (r i) (f i))
    (zero : ∀ z, Off z → ∑ i, f i z = 0) :
    (live (line ∘ sampleWord (g := g) enc u) (fun z => ∑ i, f i z)).card ≤
      ∑ i, r i * Fintype.card Q ^ expense d g (c i) := by
  let M := fun i (x y : Bundle Q d g) => f i (packed enc u x y)
  have bound : (Live.diagonal (fun x y => ∑ i, M i x y)).card ≤
      ∑ i, r i * Fintype.card Q ^ expense d g (c i) := by
    apply diagonal_budget (M := M)
    · intro i
      obtain ⟨t,le,h⟩ := cost i
      exact ⟨_,Nat.mul_le_mul_right _ le,packed_read enc u g h⟩
    · exact fun x y ne => zero _ (packed_off faith u ne)
  simpa only [M,Live.diagonal,packed_line,live,Function.comp_apply] using bound

theorem packed_density [Fintype W] (a : W) {enc : ℕ → (R → Q) → W}
    (faith : Faithful d g enc) (u : Q)
    (cost : ∀ i, Readable (c i) (r i) (f i))
    (zero : ∀ z, Off z → ∑ i, f i z = 0) :
    Fintype.card Q ^ width d g * (live line (fun z => ∑ i, f i z)).card ≤
      Fintype.card W ^ d * ∑ i, r i * Fintype.card Q ^ expense d g (c i) := by
  rw [← bundle_card]
  apply orbit_bound a _ (sampleWord (g := g) enc u)
  intro p
  exact packed_support faith u (fun i => rename_read p (cost i))
    (fun z h => zero _ ((rename_off p z).mpr h))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
