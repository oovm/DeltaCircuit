import DeltaCircuitAlgebraicComplexity.ValiantSweepCore

/-! A fixed core simultaneously defeats every compatible choice of
cuts. The exceptional off-diagonal addresses never affect its diagonal. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype Q] {d m n k B : ℕ} {a b : Q}
  {g : J → Ports Q d → K} {c : J → Side} {r : J → ℕ} {S : Finset J}

def Meets (S : Finset J) (d : ℕ) (c : J → Side) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ Cross d (c i) (c j)

theorem must_cross (base : Q) (ok : Candidate g (fun i => r i + B) m n B S)
    (root : ∀ i, c i 0 = true)
    (cost : ∀ j, Separated (fun x y => g j (join (c j) x y)) (r j))
    (large : ∀ j, m ≤ (boundary (c j) d).card) : Meets S d c := by
  obtain ⟨rich,E,cap,bad,zero⟩ := ok
  let f := fun j => mask E (g j)
  have same (z) (out : z ∉ E) : subtotal f S z = subtotal g S z :=
    sum_congr rfl fun _ _ => ite_eq_right out
  have diag : live line (subtotal g S) = live line (subtotal f S) := by
    ext x
    have keep : line x ∉ E := fun h => bad _ h rfl
    simp only [live,mem_filter,same _ keep]
  have vanish (z) (off : Off z) : subtotal f S z = 0 := by
    by_cases hz : z ∈ E
    · simp [subtotal,f,mask,hz]
    · exact (same z hz).trans (zero z off hz)
  by_contra no
  have bound := isolated S f c root
    (fun i hi j hj ne cross => no ⟨i,hi,j,hj,ne,cross⟩)
    (fun i => mask_cost (cost i) E) large base vanish
  apply rich.not_ge
  rw [diag]
  exact bound.trans (Nat.mul_le_mul_right _
    (sum_le_sum (fun i _ => Nat.add_le_add_left (by omega : E.card ≤ B) _)))

theorem start_core [Fintype J]
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (hd : m ≤ d) (few : (∑ i, r i) + Fintype.card J ^ 2 * n < Fintype.card Q ^ m) :
    Candidate g (fun i => r i + Fintype.card J * n) m n (Fintype.card J * n) univ := by
  refine ⟨?_,∅,by simp,by simp,?_⟩
  · have diag : live line (subtotal g univ) = univ := by
      refine eq_univ_of_forall fun x => mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [subtotal,← eq,diagonal_input,ite_eq_left (show (line x).1 = (line x).2 from rfl)]
      exact one_ne_zero
    unfold Rich
    rw [diag,card_univ,Fintype.card_fun,Fintype.card_fin,sum_add_distrib,
      sum_const,card_univ,smul_eq_mul,← Nat.mul_assoc,← sq]
    let _ : Nonempty Q := ⟨a⟩
    have h := Nat.mul_lt_mul_of_pos_right few (pow_pos (Fintype.card_pos (α := Q)) (d-m))
    rwa [← pow_add,Nat.add_sub_of_le hd] at h
  · intro z off _
    rw [subtotal,← eq,diagonal_input,ite_eq_right off]

def FarTight (g : J → Ports Q d → K) (k n : ℕ) (S : Finset J) : Prop :=
  ∀ T U : Finset J, T.Nonempty → U.Nonempty → Disjoint T U → T ∪ U = S →
    n < ((cancels g T U).filter fun z => k < (breaksAt z).card).card

theorem unscreen (h : Tight (screened g k) n S) : FarTight g k n S := by
  intro T U ht hu dis e
  apply lt_of_lt_of_le (h T U ht hu dis e)
  apply card_le_card
  intro z hz
  obtain ⟨off,nt,nu,sum⟩ := (mem_filter.mp hz).2
  have pull (A : Finset J) : subtotal (screened g k) A z = sieve K k z * subtotal g A z := by
    simp only [subtotal,screened,mul_sum]
  rw [pull] at nt nu
  rw [pull,pull,← mul_add] at sum
  have nz := left_ne_zero_of_mul nt
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,off,right_ne_zero_of_mul nt,
    right_ne_zero_of_mul nu,(mul_eq_zero.mp sum).resolve_left nz⟩,sieve_far off nz⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
