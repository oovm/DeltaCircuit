import DeltaCircuitAlgebraicComplexity.ValiantSweepThreeCover
import DeltaCircuitAlgebraicComplexity.ValiantChainAddresses

/-! The same square chain admits polynomial branching programs and
defeats every polynomial budget for wide XOR triples of coefficient
readings. The triple may be chosen anew at each length. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live Mixed
open scoped Classical

variable {K : Type} [Field K] {n : ℕ}

def WideTriple (d : ℕ) (c e : Side) : Prop :=
  c 0 = true ∧ d/2 ≤ (boundary c d).card ∧ d/2 ≤ (boundary e d).card ∧
    d/2 ≤ (boundary (turnCut c e) d).card

theorem wide_triple_exists (d : ℕ) : ∃ c e, WideTriple d c e := by
  let c : Side := fun i => decide (i % 2 = 0)
  let e : Side := fun i => decide (i % 4 < 2)
  have count (v : Side) (b : ℕ) (hb : b ≤ 1)
      (diff : ∀ i, v (2*i+b) ≠ v (2*i+b+1)) : d/2 ≤ (boundary v d).card := by
    rw [← card_range (d/2)]
    apply card_le_card_of_injOn (fun i => 2*i+b)
    · intro i hi
      have := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (show 2*i+b < d by omega),diff i⟩
    · intro i _ j _ eq
      dsimp only at eq
      omega
  refine ⟨c,e,rfl,count c 0 (by decide) ?_,count e 1 (by decide) ?_,
    count (turnCut c e) 0 (by decide) ?_⟩
  · intro i eq
    simp only [c,decide_eq_decide] at eq
    omega
  · intro i eq
    simp only [e,decide_eq_decide] at eq
    omega
  · intro i
    have h : e (2*i+0) = e (2*i+0+1) := by
      simp only [e,decide_eq_decide]
      omega
    rw [turnCut,turnCut,h]
    cases e (2*i+0+1) <;> simp [c]

def sampleCoeff (P : MvPolynomial (Chain.Vars n) K) (z : Ports (Fin (n+1)) (n+1)) : K :=
  P.coeff (Mixed.powers ((Chain.slots n).map (pick (input 0 0 z ∘ Address.number))))

theorem sample_square (K : Type) [Field K] (z : Ports (Fin (n+1)) (n+1)) :
    sampleCoeff (squareEntry K n) z = target K (List.range (n+1+1)) 0 0 (input 0 0 z) := by
  have reindex (l : List (Option (Fin (n+1)))) (a b : Fin (n+1)) :
      wires (input 0 0 z ∘ Address.number) l a b ↔
      wires (input 0 0 z) (l.map Address.number) a b := by
    induction l generalizing b with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons,wires,Function.comp_apply,ih]
  rw [sampleCoeff,squareEntry,coefficient K _ (slots_nodup n)]
  simp only [target,reindex,Address.numbering]

def TripleReading (P : MvPolynomial (Chain.Vars n) K) (budget : ℕ) : Prop :=
  ∃ (c e : Side) (J : Type) (_ : Fintype J) (cost : ℕ) (f : J → Ports (Fin (n+1)) (n+1) → K),
    WideTriple (n+1) c e ∧ Fintype.card J * cost ≤ budget ∧
    (∀ z, sampleCoeff P z = ∑ i, f i z) ∧ ∀ i, ThreeRead c e cost (f i)

theorem triple_reading_bound {budget : ℕ} (low : TripleReading (squareEntry K n) budget) :
    (n+1)^((n+1)/2) ≤ 50 * budget^8 := by
  obtain ⟨c,e,J,inst,cost,f,⟨root,mid,left,right⟩,cap,eq,read⟩ := low
  have same (z) := (sample_square K (n := n) z).symm.trans (eq z)
  have bound := three_cover_bound root mid left right (by omega) same read
  rw [Fintype.card_fin] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 8))

theorem no_triple_budget (K : Type) [Field K] (A k n : ℕ)
    (large : 50*A^8 < n+1) (long : k*8+1 ≤ (n+1)/2) :
    ¬ TripleReading (squareEntry K n) (A*(n+1)^k) := by
  intro low
  have bound := triple_reading_bound low
  rw [mul_pow,← pow_mul,← mul_assoc] at bound
  have gap := Nat.mul_lt_mul_of_pos_right large (pow_pos (Nat.succ_pos n) (k*8))
  rw [mul_comm (n+1),← pow_succ] at gap
  exact gap.not_ge ((Nat.pow_le_pow_right (Nat.succ_pos n) long).trans bound)

theorem branch_vs_triple (K : Type) [Field K] :
    Chain.family K ∈ VBP K ∧
    ¬ ∃ A k : ℕ, ∀ n, TripleReading (squareEntry K n) (A*(n+1)^k) := by
  refine ⟨Chain.family_in_vbp K,?_⟩
  rintro ⟨A,k,small⟩
  let n := 50*A^8 + 2*(k*8+1)
  exact no_triple_budget K A k n (by unfold n; omega) (by unfold n; omega) (small n)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
