import DeltaCircuitInteractive.PCPClauseChain

namespace DeltaCircuit.Interactive.PCP.ThreeCNF

open Hadamard Hadamard.Alphabet BLR Finset

variable {A R : Type} {k : ℕ}

variable (F : R → View A k) (w : A → Bool)

def flag (r : R) (b : Cube k) (i : Fin (k+1)) : Bool :=
  decide ((F r).check b = false ∧ ∀ j : Fin k, j.val < i.val → w ((F r).addr j) = b j)

def extend : Var A R k → Bool :=
  Sum.elim w fun z => flag F w z.1 z.2.1 z.2.2

theorem original_extend : original (extend F w) = w := rfl

theorem start_ok (r : R) (b : Cube k) :
    (compile F (r,b,.inl false)).holds (extend F w) = true := by
  cases h : (F r).check b <;> simp [compile, unit_holds, extend, aux, flag, h]

theorem step_ok (r : R) (b : Cube k) (i : Fin k) :
    (compile F (r,b,.inr i)).holds (extend F w) = true := by
  change ((flag F w r b i.castSucc == false) || (w ((F r).addr i) == !b i) ||
    (flag F w r b i.succ == true)) = true
  by_cases prev : flag F w r b i.castSucc = true
  · by_cases eq : w ((F r).addr i) = b i
    · have next : flag F w r b i.succ = true := by
        simp only [flag, decide_eq_true_eq, Fin.val_castSucc, Fin.val_succ] at prev ⊢
        refine ⟨prev.1, fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | he
        · exact prev.2 j lt
        · exact Fin.ext he ▸ eq
      simp [next]
    · cases hi : w ((F r).addr i) <;> cases hb : b i <;> simp_all
  · simp [Bool.eq_false_iff.mpr prev]

theorem last_flag (r : R) (b : Cube k) :
    flag F w r b (Fin.last k) = true ↔
      b = answers (F r) w ∧ View.accepts F w r = false := by
  simp only [flag, decide_eq_true_eq, Fin.val_last]
  constructor
  · rintro ⟨bad, same⟩
    have eq : b = answers (F r) w := funext fun i => (same i i.isLt).symm
    rw [eq] at bad
    exact ⟨eq, bad⟩
  · rintro ⟨rfl, bad⟩
    exact ⟨bad, fun _ _ => rfl⟩

end DeltaCircuit.Interactive.PCP.ThreeCNF
