import DeltaCircuitAlgebraicComplexity.ValiantReadImpostor

/-! The same polynomial passes all row and column experiments. The choices
of positions, subsets, and representatives can depend on the candidate.
Any two distinct words then expose a wrong coefficient. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

open Quartic
variable {K : Type} [Field K] {n k : ℕ}

theorem fan_fixed {A B : Type} (K : Type) [Field K] (l r : State n) (c : ℕ)
    (f : A ↪ State n) (g : B ↪ State n) (L H : State n → State n)
    (i : Option (State n)) (out : Address.number i ∉ ({0,l.val,c,r.val,n+1} : Finset ℕ)) :
    unitLayer (test K l r c f g L H) i := by
  simp only [mem_insert,mem_singleton,not_or] at out
  intro a b
  funext z
  simp only [test,fan,ite_eq_right out.1,ite_eq_right out.2.1,
    ite_eq_right out.2.2.1,ite_eq_right out.2.2.2.1,ite_eq_right out.2.2.2.2]
  split <;> rfl

theorem mimic_observe {A B : Type} (K : Type) [Field K] {l r : State n} {c : ℕ}
    (hl : 0 < l.val) (lc : l.val < c) (cr : c < r.val) (long : 5 < n+2)
    (f : A ↪ State n) (g : B ↪ State n) (L H : State n → State n) (i : A × B) :
    (aeval (test K l r c f g L H) (mimic K n 5) i).snd = Pi.single i 1 := by
  let S : Finset (Option (State n)) := {some 0,some l,some ⟨c,by omega⟩,some r,none}
  have few : S.card ≤ 5 := by
    have le : ∀ x : Option (State n), ∀ T, (insert x T : Finset _).card ≤ T.card + 1 :=
      fun _ _ => card_insert_le _ _
    unfold S
    apply (le _ _).trans
    apply Nat.add_le_add_right
    apply (le _ _).trans
    apply Nat.add_le_add_right
    apply (le _ _).trans
    apply Nat.add_le_add_right
    apply (le _ _).trans
    simp
  have fixed (j : Option (State n)) (hj : j ∉ S) : unitLayer (test K l r c f g L H) j := by
    apply fan_fixed
    cases j with
    | none => simp [S] at hj
    | some j =>
      simp only [S,mem_insert,mem_singleton,Option.some.injEq,reduceCtorEq,or_false,
        not_or,Fin.ext_iff] at hj
      simp only [Address.number,mem_insert,mem_singleton,not_or]
      exact ⟨hj.1,hj.2.1,hj.2.2.1,hj.2.2.2,j.isLt.ne⟩
  rw [mimic_matches _ S few long fixed]
  exact observe K hl lc cr f g L H i

theorem mimic_cost_bound (n k : ℕ) :
    mimicCost n k ≤ (7^k+5)*(n+1)^(2*k+3) := by
  have le : 1+3*(n+1)*(n+2) ≤ 7*(n+1)^2 := by nlinarith
  have high := Nat.pow_le_pow_left le k
  rw [mul_pow,← pow_mul] at high
  have step := Nat.pow_le_pow_right (Nat.succ_pos n) (show 2*k ≤ 2*k+3 by omega)
  have cubic := Nat.pow_le_pow_right (Nat.succ_pos n) (show 3 ≤ 2*k+3 by omega)
  unfold mimicCost
  rw [add_mul (7^k) 5]
  have extra : 1+(n+2)*((n+1)^2*2) ≤ 5*(n+1)^3 := by
    nlinarith only [Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3)]
  exact Nat.add_le_add (high.trans (Nat.mul_le_mul_left _ step))
    (extra.trans (Nat.mul_le_mul_left 5 cubic))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
