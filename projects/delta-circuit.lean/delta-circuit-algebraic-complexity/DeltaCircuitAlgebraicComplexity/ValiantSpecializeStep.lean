import DeltaCircuitAlgebraicComplexity.ValiantSpecializeFormula

/-! Identify the last shared gate, preserving the branch restriction on multiplication. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

open Filter

variable {F : ℕ → Type} [∀ i, Field (F i)] {K σ : Type} [Field K]
  {φ : (∀ i, F i) →+* K} {m : Mode} {n : ℕ}

theorem zero_stock {S : Pool σ K} (r : Stock m S n) (e : n = 0) :
    S = {x | Atom x} := by
  cases r with
  | initial => rfl
  | extend _ g => cases g <;> omega

theorem peel {S : Pool σ K} (r : Stock m S n) (hn : n ≠ 0) :
    ∃ o : Op, ∃ z : Pool σ K × MvPolynomial σ K × MvPolynomial σ K,
      Stock m z.1 (n-1) ∧ z.2.1 ∈ z.1 ∧ z.2.2 ∈ z.1 ∧
      (o = .times → m = .circuit ∨ Atom z.2.2) ∧
      S = insert (o.eval z.2.1 z.2.2) z.1 := by
  cases r with
  | initial => exact (hn rfl).elim
  | extend old g =>
    cases g with
    | @add p q a b => exact ⟨.plus,(_,p,q),old,a,b,by simp,rfl⟩
    | @sub p q a b => exact ⟨.minus,(_,p,q),old,a,b,by simp,rfl⟩
    | @mul p q a b ok => exact ⟨.times,(_,p,q),old,a,b,fun _ => ok,rfl⟩

/-- The second operand of a branching multiplication remains an atom.
Uniqueness identifies the atom with the existing shared value. -/
theorem lift_gate [Finite σ] (a : Agrees φ) (o : Op)
    {S : Pool σ K} {p r : MvPolynomial σ K} {t : ∀ i, MvPolynomial σ (F i)}
    (hp : p ∈ S) (hr : r ∈ S) (tr : Tracks φ r t)
    (ok : ∀ᶠ i in large, o = .times → m = .circuit ∨ Atom (t i)) :
    Step m S 1 (insert (o.eval p r) S) := by
  cases o with
  | plus => exact .add hp hr
  | minus => exact .sub hp hr
  | times =>
    apply Step.mul hp hr
    by_cases e : m = .circuit
    · exact .inl e
    obtain ⟨u,hu,tu⟩ := track_atom φ (q := t) (ok.mono fun _ h => (h rfl).resolve_left e)
    have eq : r = u := tr.unique tu a (.of_forall fun _ => rfl)
    exact .inr (eq.symm ▸ hu)

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
