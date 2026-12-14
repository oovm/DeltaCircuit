import DeltaCircuitAlgebraicComplexity.ValiantBlockRead

/-! Truncate a product of commuting corrections. The exceptional positions
may be different in every summand. No division is needed. -/

namespace DeltaCircuit.AlgebraicComplexity.Valiant.SparseOperators
variable {I M : Type} [AddCommGroup M] (T : I → M →+ M)

def full : List I → M →+ M
  | [] => AddMonoidHom.id M
  | i::l => (T i).comp (full l)

def trim : List I → ℕ → M →+ M
  | [],_ => AddMonoidHom.id M
  | _::_,0 => AddMonoidHom.id M
  | i::l,k+1 => trim l (k+1) + ((T i) - AddMonoidHom.id M).comp (trim l k)

theorem fixed (comm : ∀ i j x, T i (T j x) = T j (T i x))
    (i : I) (x : M) (hx : T i x = x) (l : List I) (k : ℕ) :
    T i (trim T l k x) = trim T l k x := by
  induction l generalizing k with
  | nil => exact hx
  | cons j l ih =>
    cases k with
    | zero => exact hx
    | succ k =>
      simp only [trim,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
        AddMonoidHom.sub_apply,AddMonoidHom.id_apply,map_add,map_sub,comm i j,ih]

open scoped Classical in
noncomputable def bad (x : M) (l : List I) := (l.filter fun i => decide (T i x ≠ x)).length

theorem exact_on (comm : ∀ i j x, T i (T j x) = T j (T i x))
    (x : M) (l : List I) (k : ℕ) (few : bad T x l ≤ k) :
    trim T l k x = full T l x := by
  classical
  induction l generalizing k with
  | nil => rfl
  | cons i l ih =>
    have count : bad T x (i::l) = if T i x = x then bad T x l else bad T x l + 1 := by
      by_cases h : T i x = x <;> simp [bad,h]
    rw [count] at few
    have next : bad T x l ≤ k := by split at few <;> omega
    have step : full T (i::l) x = T i (trim T l k x) := by
      rw [ih k next]
      rfl
    rw [step]
    by_cases h : T i x = x
    · rw [fixed T comm i x h l k]
      cases k with
      | zero =>
        cases l <;> rfl
      | succ k =>
        simp only [trim,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
          AddMonoidHom.sub_apply,AddMonoidHom.id_apply,fixed T comm i x h,sub_self,add_zero]
    · rw [ite_eq_right h] at few
      cases k with
      | zero => omega
      | succ k =>
        simp only [trim,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,
          AddMonoidHom.id_apply,ih k (by omega),ih (k+1) next]
        abel

theorem exact_sum {J : Type} (comm : ∀ i j x, T i (T j x) = T j (T i x))
    (s : Finset J) (f : J → M) (l : List I) (k : ℕ)
    (few : ∀ j ∈ s, bad T (f j) l ≤ k) :
    trim T l k (∑ j ∈ s, f j) = full T l (∑ j ∈ s, f j) := by
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl (fun j hj => exact_on T comm _ l k (few j hj))

end DeltaCircuit.AlgebraicComplexity.Valiant.SparseOperators
