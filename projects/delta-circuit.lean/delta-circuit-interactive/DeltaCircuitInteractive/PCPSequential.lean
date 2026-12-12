import DeltaCircuitInteractive.PCPSchedule

namespace DeltaCircuit.Interactive.PCP

variable {A X R S : Type} {q k : ℕ}

namespace Schedule

theorem answers_length (p : Schedule A) (w : A → Bool) : (p.answers w).length = p.cost := by
  induction p with
  | start => rfl
  | ask p next ih => exact congrArg Nat.succ ih

/-- Run the second schedule with a fresh history. The newest answers
are at the front, so a prefix hides the entire first run. -/
def followedBy (p : Schedule A) : Schedule A → Schedule A
  | .start => p
  | .ask s next => (p.followedBy s).ask fun h => next (h.take s.cost)

theorem followedBy_cost (p s : Schedule A) :
    (p.followedBy s).cost = p.cost + s.cost := by
  induction s with
  | start => rfl
  | ask s next ih => exact congrArg Nat.succ ih

theorem followedBy_answers (p s : Schedule A) (w : A → Bool) :
    (p.followedBy s).answers w = s.answers w ++ p.answers w := by
  induction s with
  | start => rfl
  | ask s next ih =>
    change w (next (((p.followedBy s).answers w).take s.cost)) ::
      (p.followedBy s).answers w = w (next (s.answers w)) :: (s.answers w ++ p.answers w)
    rw [ih, ← s.answers_length w, List.take_left]

end Schedule

namespace Strategy

/-- Share the proof, but select the two tapes independently. -/
def both (P : Strategy X A R q) (Q : Strategy X A S k) : Strategy X A (R × S) (q + k) where
  plan x r := (P.plan x r.1).followedBy (Q.plan x r.2)
  read x r h :=
    let n := (Q.plan x r.2).cost
    P.read x r.1 (h.drop n) && Q.read x r.2 (h.take n)
  bound x r := by
    rw [Schedule.followedBy_cost]
    exact Nat.add_le_add (P.bound x r.1) (Q.bound x r.2)

theorem both_accept (P : Strategy X A R q) (Q : Strategy X A S k)
    (x : X) (r : R) (s : S) (w : A → Bool) :
    (P.both Q).verifier.accept x (r, s) w =
      (P.verifier.accept x r w && Q.verifier.accept x s w) := by
  simp only [verifier, both, Schedule.followedBy_answers, ← (Q.plan x s).answers_length w,
    List.drop_left, List.take_left]

end Strategy

end DeltaCircuit.Interactive.PCP
