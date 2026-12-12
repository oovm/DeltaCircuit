import DeltaCircuitInteractive.PCPExpansionTable

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Routing

open Finset

open Walk

variable {n t : ℕ}

def directed {X : Type} (p : Equiv.Perm X) (back : Bool) (x : X) : X :=
  if back then p.symm x else p x

/-- An idle step uses no cell. On an active port, reversal exchanges
the two banks of the stored permutation. -/
def step (T : Table n) (i : Fin 32) (back : Bool) (x : Fin n) : Fin n × ℕ :=
  match (@finSumFinEquiv 16 16).symm i with
  | .inr _ => (x, 0)
  | .inl j =>
    match (@finSumFinEquiv 8 8).symm j with
    | .inl k => (read T.cells k back x, 1)
    | .inr k => (read T.cells k (!back) x, 1)

theorem step_spec (T : Table n) (i : Fin 32) (back : Bool) (x : Fin n) :
    (step T i back x).1 = directed ((lazyWalk (walkBase T.family)).step i) back x ∧
    (step T i back x).2 ≤ 1 := by
  obtain ⟨i,rfl⟩ := (@finSumFinEquiv 16 16).surjective i
  cases i with
  | inr j =>
    cases back <;> simp only [step, directed, lazyWalk, join, Equiv.symm_apply_apply,
      Sum.elim_inr, idle] <;> exact ⟨rfl, by decide⟩
  | inl j =>
    obtain ⟨j,rfl⟩ := (@finSumFinEquiv 8 8).surjective j
    cases j <;> cases back <;> simp only [step, directed, lazyWalk, join, reverse,
      Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] <;> exact ⟨rfl, le_rfl⟩

def follow (T : Table n) (back : Bool) : (t : ℕ) → (Fin t → Fin 32) → Fin n → Fin n × ℕ
  | 0, _, x => (x, 0)
  | t+1, w, x =>
    let rest := fun i : Fin t => w i.succ
    if back then
      let a := follow T back t rest x
      let b := step T (w 0) back a.1
      (b.1, a.2 + b.2)
    else
      let a := step T (w 0) back x
      let b := follow T back t rest a.1
      (b.1, a.2 + b.2)

theorem follow_spec (T : Table n) (back : Bool) (w : Fin t → Fin 32) (x : Fin n) :
    (follow T back t w x).1 =
      directed (Walk.View.route (lazyWalk (walkBase T.family)) t w) back x ∧
    (follow T back t w x).2 ≤ t := by
  induction t generalizing x with
  | zero => cases back <;> exact ⟨rfl, le_rfl⟩
  | succ t ih =>
    let rest := fun i : Fin t => w i.succ
    cases back with
    | false =>
      have a := step_spec T (w 0) false x
      have b := ih rest (step T (w 0) false x).1
      change (follow T false t rest (step T (w 0) false x).1).1 = _ ∧
        (step T (w 0) false x).2 + (follow T false t rest (step T (w 0) false x).1).2 ≤ t+1
      refine ⟨?_, (Nat.add_le_add a.2 b.2).trans_eq (Nat.add_comm _ _)⟩
      rw [b.1, a.1]
      rfl
    | true =>
      have a := ih rest x
      have b := step_spec T (w 0) true (follow T true t rest x).1
      change (step T (w 0) true (follow T true t rest x).1).1 = _ ∧
        (follow T true t rest x).2 + (step T (w 0) true (follow T true t rest x).1).2 ≤ t+1
      refine ⟨?_, Nat.add_le_add a.2 b.2⟩
      rw [b.1, a.1]
      rfl

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Routing
