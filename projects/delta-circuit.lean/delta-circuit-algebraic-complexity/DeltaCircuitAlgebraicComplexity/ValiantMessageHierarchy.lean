import DeltaCircuitAlgebraicComplexity.ValiantMessageSum
import DeltaCircuitAlgebraicComplexity.NisanVBP

/-!
Adjacent alphabet sizes give a strict hierarchy for additive one-way
protocols on alternating coefficient tables, even with polynomial overhead.
The witness is a commutative polynomial family with compressed states.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Address
open Matrix MvPolynomial

variable {K : Type} [Field K]

abbrev Tables (K : Type) := ∀ n, Matrix (Index n) (Index n) K

/-- Count the sum of available message slots across the summands.
The sender's scalar and the response functions are unrestricted. -/
def Channels (K : Type) [Field K] (r : ℕ) : Set (Tables K) :=
  {M | ∃ u : ℕ → ℕ, Bounded u ∧ ∀ n, ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
    (P : Protocol A B (Index n) K),
    Fintype.card A * Fintype.card B ≤ u n * r^(n+1) ∧ M n = P.output}

theorem channels_mono {r s : ℕ} (h : r ≤ s) : Channels K r ⊆ Channels K s := by
  rintro M ⟨u,hu,all⟩
  refine ⟨u,hu,fun n => ?_⟩
  obtain ⟨A,B,ia,ib,P,c,e⟩ := all n
  exact ⟨A,B,ia,ib,P,c.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)),e⟩

def reduce (r n : ℕ) (x : Fin (n+1)) : Fin (r+1) :=
  ⟨x.val % (r+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def witness (K : Type) [Field K] (r : ℕ) : Tables K :=
  fun n => table (Compressed.candidate K (reduce r n))

theorem witness_rank (K : Type) [Field K] {r n : ℕ} (h : r ≤ n) :
    (witness K r n).rank = (r+1)^(n+1) := by
  have onto : Function.Surjective (reduce r n) := by
    intro j
    exact ⟨⟨j.val,by omega⟩,Fin.ext (Nat.mod_eq_of_lt j.isLt)⟩
  rw [witness, Compressed.table_rank K _ onto,Fintype.card_fin]

theorem witness_upper (K : Type) [Field K] (r : ℕ) : witness K r ∈ Channels K (r+1) := by
  refine ⟨_,LowDegree.constant 1,fun n => ?_⟩
  let P := compressedProtocol (fun _ : Unit => reduce r n) (fun _ => (1 : K))
  refine ⟨Unit,Word (Fin (r+1)) (n+1),inferInstance,inferInstance,P,?_,?_⟩
  · simp [Word]
  · ext x y
    simp [witness, Compressed.table_entry, P, Protocol.output, compressedProtocol]

private theorem doubling (r : ℕ) (hr : 0 < r) : 2*r^r ≤ (r+1)^r := by
  have aux (k : ℕ) : (r+k)*r^k ≤ (r+1)^k*r := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      calc
        _ = (r+k)*r^k*r + r^k*r := by ring
        _ ≤ (r+1)^k*r*r + (r+1)^k*r :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ih)
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
        _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ hr
  convert aux r using 1
  ring

theorem successor_gap (r : ℕ) (hr : 0 < r) {u : ℕ → ℕ} (hu : Bounded u) :
    ∃ n, r ≤ n ∧ u n * r^(n+1) < (r+1)^(n+1) := by
  obtain ⟨a,d,le⟩ := hu
  obtain ⟨j,gap⟩ := Nisan.exponential_gap (a*r^d) d
  have jpos : 0 < j := by
    by_contra! small
    rw [show j = 0 by omega,pow_zero] at gap
    omega
  let n := r*(j+1)-1
  have ne : n+1 = r*(j+1) := Nat.sub_add_cancel (Nat.mul_pos hr (Nat.succ_pos _))
  have rn : r ≤ n := by
    have hh := Nat.mul_le_mul_left r (show 2 ≤ j+1 by omega)
    omega
  have lt : u n < 2^(j+1) := by
    apply (le n).trans_lt
    rw [ne, mul_pow, ← mul_assoc,pow_succ]
    omega
  refine ⟨n,rn,?_⟩
  calc
    _ < 2^(j+1) * r^(n+1) := Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos hr)
    _ = (2*r^r)^(j+1) := by rw [ne, pow_mul, mul_pow]
    _ ≤ (r+1)^(n+1) := by
      rw [ne,pow_mul]
      exact Nat.pow_le_pow_left (doubling r hr) _

theorem witness_lower (K : Type) [Field K] (r : ℕ) (hr : 0 < r) :
    witness K r ∉ Channels K r := by
  rintro ⟨u,hu,all⟩
  obtain ⟨n,hn,gap⟩ := successor_gap r hr hu
  obtain ⟨A,B,ia,ib,P,c,e⟩ := all n
  have rank := witness_rank K hn
  rw [e] at rank
  exact gap.not_ge (rank ▸ P.rank_le.trans c)

theorem strict (K : Type) [Field K] (r : ℕ) (hr : 0 < r) :
    Channels K r ⊂ Channels K (r+1) :=
  ⟨channels_mono (Nat.le_succ _), fun reverse => witness_lower K r hr
    (reverse (witness_upper K r))⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Address
