import DeltaCircuitInteractive.PCPSequential

namespace DeltaCircuit.Interactive.PCP.Strategy

variable {X A R S : Type} {q : ℕ}

def onTapes (P : Strategy X A R q) (f : S → R) : Strategy X A S q where
  plan x s := P.plan x (f s)
  read x s := P.read x (f s)
  bound x s := P.bound x (f s)

variable (P : Strategy X A R q)

/-- All rounds must accept. A tape is a tuple, with replacement.
The empty tuple takes no queries and is accepted. -/
def amplify (P : Strategy X A R q) : (t : ℕ) → Strategy X A (Fin t → R) (q * t)
  | 0 => ⟨fun _ _ => .start, fun _ _ _ => true, fun _ _ => Nat.zero_le _⟩
  | t + 1 => ((P.amplify t).both P).onTapes fun rs => (fun i => rs i.succ, rs 0)

theorem amplify_accept (t : ℕ) (x : X) (rs : Fin t → R) (w : A → Bool) :
    (P.amplify t).verifier.accept x rs w = true ↔
      ∀ i, P.verifier.accept x (rs i) w = true := by
  induction t with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ t ih =>
    change ((P.amplify t).both P).verifier.accept x
      (fun i => rs i.succ, rs 0) w = true ↔ _
    rw [both_accept, Bool.and_eq_true, ih, Fin.forall_fin_succ, and_comm]

theorem amplify_cost (t : ℕ) (x : X) (rs : Fin t → R) :
    ((P.amplify t).plan x rs).cost ≤ q * t :=
  (P.amplify t).bound x rs

end DeltaCircuit.Interactive.PCP.Strategy
