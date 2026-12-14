import DeltaCircuitAlgebraicComplexity.ValiantBlockExcess

/-! The full product of block operators is determined by the unit values.
A partial product still remembers formal variables in the untouched blocks. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.BlockRead
open MvPolynomial Finset SparseOperators

variable {I A K : Type} [DecidableEq I] [DecidableEq A] [Fintype A] [Field K]

def freeze (l : List I) (z : I → A) (x : I × A) : Poly I A K :=
  if x.1 ∈ l then C (unit z x) else X x

theorem pin_full (i : I) (a : A) (l : List I) (p : Poly I A K) (fresh : i ∉ l) :
    bind₁ (pin i a) (full fixBlock l p) = full fixBlock l (bind₁ (pin i a) p) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons,not_or] at fresh
    obtain ⟨ne,h⟩ := fresh
    simp only [full,AddMonoidHom.comp_apply,fix_apply,map_sum,map_mul,bind₁_X_right]
    rw [← ih h]
    refine sum_congr rfl fun b _ => ?_
    rw [show pin (K := K) i a (j,b) = X (j,b) by simp [pin,Ne.symm ne],
      bind₁_bind₁,bind₁_bind₁]
    congr 3
    funext x
    by_cases hi : x.1 = i
    · simp [pin,hi,ne,apply_ite]
    by_cases hj : x.1 = j
    · simp [pin,hj,Ne.symm ne,apply_ite]
    simp [pin,hj,hi]

omit [Fintype A] in
theorem freeze_cons (i : I) (a : A) (l : List I) (z : I → A) (p : Poly I A K) :
    bind₁ (freeze l z) (bind₁ (pin i a) p) =
      bind₁ (freeze (i::l) (Function.update z i a)) p := by
  rw [bind₁_bind₁]
  congr 2
  funext x
  by_cases hi : x.1 = i
  · simp [pin,freeze,hi,unit,apply_ite]
  simp [pin,freeze,hi,unit,Function.update_of_ne]

theorem full_congr (l : List I) (nd : l.Nodup) (p q : Poly I A K)
    (same : ∀ z, bind₁ (freeze l z) p = bind₁ (freeze l z) q) [Nonempty A] :
    full fixBlock l p = full fixBlock l q := by
  induction l generalizing p q with
  | nil =>
    obtain ⟨a⟩ := ‹Nonempty A›
    have h := same (fun _ => a)
    have e : freeze (K := K) [] (fun _ : I => a) = X := by funext x; simp [freeze]
    rw [e,bind₁_X_left] at h
    exact h
  | cons i l ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    simp only [full,AddMonoidHom.comp_apply,fix_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [pin_full i a _ _ fresh,pin_full i a _ _ fresh]
    congr 1
    exact ih rest _ _ (fun z => by rw [freeze_cons,freeze_cons,same])

variable [Fintype I]

theorem normalized {q : Poly I A K} (cap : q.totalDegree ≤ Fintype.card I)
    (zeros : ∀ i, erase i q = 0) (l : List I) :
    full fixBlock l q = q := by
  have fixedQ (i : I) : fixBlock i q = q := by
    conv_lhs => rw [as_sum q,map_sum]
    conv_rhs => rw [as_sum q]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨z,rfl⟩ := support_record cap zeros hd
    simpa using fix_away z 0 (q.coeff (index z)) i (by simp)
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [full,AddMonoidHom.comp_apply,ih,fixedQ]

theorem restore [Nonempty A] {p q : Poly I A K} {k : ℕ}
    (cap : p.totalDegree ≤ Fintype.card I + k) (zeros : ∀ i, erase i p = 0)
    (qc : q.totalDegree ≤ Fintype.card I) (qz : ∀ i, erase i q = 0)
    (same : ∀ z, eval (unit z) p = eval (unit z) q) :
    trim fixBlock (univ : Finset I).toList k p = q := by
  rw [trimmed cap zeros _ (nodup_toList _)]
  refine (full_congr _ (nodup_toList _) p q ?_).trans (normalized qc qz _)
  intro z
  have e : freeze (univ : Finset I).toList z = (fun j => C (unit z j) : I × A → Poly I A K) := by
    funext x
    simp [freeze]
  rw [e,bind_scalar,bind_scalar,same]

end DeltaCircuit.AlgebraicComplexity.Valiant.BlockRead
