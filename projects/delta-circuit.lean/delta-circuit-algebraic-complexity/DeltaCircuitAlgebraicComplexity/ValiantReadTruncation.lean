import DeltaCircuitAlgebraicComplexity.ValiantReadResize

/-! Truncate the product in deviations from the identity. One polynomial
handles every choice of up to k exceptional layers and every assignment
in a commutative algebra, including arbitrary formal perturbations. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

variable {K I Q : Type} [Field K] [DecidableEq Q] [Fintype Q]

def approx (K : Type) [Field K] : List I → ℕ → Q → Q → MvPolynomial (Var I Q) K
  | [], _, a, b => if a = b then 1 else 0
  | _::_, 0, a, b => if a = b then 1 else 0
  | i::l, k+1, a, b => approx K l (k+1) a b +
      ∑ j, approx K l k a j * (X (i,j,b) - if j = b then 1 else 0)

variable {D : Type} [CommRing D] [Algebra K D]

omit [Fintype Q] in
def unitLayer (u : Var I Q → D) (i : I) : Prop :=
  ∀ j b, u (i,j,b) = if j = b then 1 else 0

theorem skip_unit {u : Var I Q → D} {i : I} (id : unitLayer u i) (l : List I) (a b : Q) :
    aeval u (entry K (i::l) a b) = aeval u (entry K l a b) := by
  simp [entry,id _ _,mul_ite]

theorem approx_correct (u : Var I Q → D) (l : List I) (nd : l.Nodup)
    (S : Finset I) (k : ℕ) (few : S.card ≤ k) (fixed : ∀ i ∈ l, i ∉ S → unitLayer u i)
    (a b : Q) : aeval u (approx K l k a b) = aeval u (entry K l a b) := by
  induction l generalizing S k b with
  | nil => rw [approx,entry]
  | cons i l ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have tail := ih rest S k few (fun j hj => fixed j (List.mem_cons_of_mem _ hj))
    by_cases mem : i ∈ S
    · have nz : 0 < k := (card_pos.mpr ⟨i,mem⟩).trans_le few
      cases k with
      | zero => omega
      | succ k =>
        have cheap := ih rest (S.erase i) k (by rw [card_erase_of_mem mem]; omega)
          (fun j hj out => fixed j (List.mem_cons_of_mem _ hj)
            (fun hj' => out (mem_erase.mpr ⟨fun e => fresh (e ▸ hj),hj'⟩)))
        rw [approx,entry,map_add,map_sum,map_sum,tail]
        simp only [map_mul,map_sub,aeval_X,cheap,apply_ite (aeval u),map_zero,map_one,
          mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
        ring
    · have id := fixed i (by simp) mem
      rw [skip_unit id]
      cases k with
      | zero =>
        rw [← tail b]
        cases l <;> simp [approx]
      | succ k =>
        rw [approx,map_add,map_sum,tail]
        have term (j : Q) :
            aeval u (approx K l k a j * (X (i,j,b) - if j = b then 1 else 0)) = 0 := by
          by_cases h : j = b <;> simp [id _ _,h]
        rw [sum_eq_zero (fun j _ => term j),add_zero]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
