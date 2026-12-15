import DeltaCircuitAlgebraicComplexity.ValiantSpecializeStock

/-! Exact equivalence between one field at all lengths and one finite field per prefix. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

open Filter

variable {F : ℕ → Type} [∀ i, Field (F i)] {K σ : Type} [Field K]
  {φ : (∀ i, F i) →+* K} {M : Model} {s : ℕ}

theorem lift_exact [Finite σ] (a : Agrees φ) (w : MvPolynomial σ ℤ)
    (h : ∀ᶠ i in large, feasible M (over (F i) w) s) : feasible M (over K w) s := by
  have get : ∃ p, feasible M p s ∧ Tracks φ p (fun i => over (F i) w) := by
    cases M with
    | formula => exact track_formula φ h
    | program m => exact track_program a h
  obtain ⟨p,hp,tp⟩ := get
  have eq := tp.unique (Tracks.int φ w) a (.of_forall fun _ => rfl)
  exact eq ▸ hp

variable {V : ℕ → Type} [∀ n, Finite (V n)] {p : ∀ n, MvPolynomial (V n) ℤ}
  {b : ℕ → ℕ}

/-- Each prefix has its own field. The quotient and its scalar map are
chosen once outside the length quantifier. -/
theorem assemble (fields : ℕ → Type) [∀ i, Field (fields i)]
    (h : ∀ N, Prefix p M b N (fields N)) :
    ∃ (L : Type) (_ : Field L) (f : (∀ i, fields i) →+* L), Agrees f ∧
      ∀ n, feasible M (over L (p n)) (b n) := by
  obtain ⟨L,field,f,a⟩ := common_field fields
  refine ⟨L,field,f,a,fun n => lift_exact a (p n) ?_⟩
  have tail : ∀ᶠ i in large, n < i := (eventually_gt_atTop n).filter_mono Nat.hyperfilter_le_atTop
  exact tail.mono fun i hi => h i ⟨n,hi⟩

theorem compact_iff :
    (∃ (L : Type) (_ : Field L), ∀ n, feasible M (over L (p n)) (b n)) ↔
      ∀ N, ∃ (L : Type) (_ : Field L) (_ : Finite L), Prefix p M b N L := by
  constructor
  · rintro ⟨L,field,h⟩ N
    obtain ⟨k,f,fin,ok,_⟩ := finite_prefix (show Prefix p M b N L from fun i => h i.val) 0
    exact ⟨k,f,fin,ok⟩
  · intro h
    choose fields inst fin ok using h
    obtain ⟨L,field,_,_,all⟩ := assemble fields ok
    exact ⟨L,field,all⟩

theorem excludes_iff :
    Excludes p M ↔ ∀ (L : Type) [Field L],
      ¬ ∃ a d : ℕ, ∀ n, feasible M (over L (p n)) (a * (n+1)^d) := by
  constructor
  · rintro h L field ⟨a,d,small⟩
    exact h.reject a d small
  · intro h a d
    by_contra! all
    obtain ⟨L,field,ok⟩ := (compact_iff (p := p) (M := M)
      (b := fun n => a * (n+1)^d)).mpr (fun N => by
        obtain ⟨k,f,fin,pass⟩ := all N
        exact ⟨k,f,fin,pass⟩)
    exact h L ⟨a,d,ok⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
