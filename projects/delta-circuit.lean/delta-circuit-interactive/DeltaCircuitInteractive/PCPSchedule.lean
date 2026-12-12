import DeltaCircuitInteractive.PCP

/-! Executable schedules for the Boolean proof oracle. Newest replies come first,
matching the history convention of the underlying adaptive probe. -/

namespace DeltaCircuit.Interactive.PCP

open DeltaCircuit.Probe DeltaCircuit.Budget

variable {A X R : Type} {q : ℕ}

abbrev Log (A : Type) := List (A × Bool)

inductive Schedule (A : Type) where
  | start
  | ask (prev : Schedule A) (address : List Bool → A)

namespace Schedule

def cost : Schedule A → ℕ
  | .start => 0
  | .ask p _ => p.cost + 1

def play (w : A → Bool) : Schedule A → Log A
  | .start => []
  | .ask p next =>
    let t := p.play w
    let i := next (t.map Prod.snd)
    (i, w i) :: t

def answers (p : Schedule A) (w : A → Bool) : List Bool := (p.play w).map Prod.snd

theorem run (p : Schedule A) :
    Run (Ask (fun i (w : A → Bool) => w i)) (fun _ => []) p.answers p.cost := by
  induction p with
  | start => exact .initial
  | ask p next ih => exact ih.extend ⟨rfl, next, fun _ => rfl⟩

theorem of_run {h : History (A → Bool)}
    (path : Run (Ask (fun i (w : A → Bool) => w i)) (fun _ => []) h q) :
    ∃ p : Schedule A, p.cost = q ∧ p.answers = h := by
  induction path with
  | initial => exact ⟨.start, rfl, rfl⟩
  | extend _ step ih =>
    obtain ⟨rfl, next, update⟩ := step
    obtain ⟨p, rfl, rfl⟩ := ih
    exact ⟨.ask p next, rfl, funext fun w => (update w).symm⟩

theorem computes_iff (f : (A → Bool) → Bool) :
    Computes (fun i (w : A → Bool) => w i) f q ↔
      ∃ p : Schedule A, p.cost ≤ q ∧ ∃ read : List Bool → Bool, ∀ w, read (p.answers w) = f w := by
  constructor
  · rintro ⟨h, k, path, decode, small⟩
    obtain ⟨p, rfl, rfl⟩ := of_run path
    exact ⟨p, small, decode⟩
  · rintro ⟨p, small, decode⟩
    exact ⟨_, _, p.run, decode, small⟩

end Schedule

/-- Input and tape select the schedule, never the proof table. -/
structure Strategy (X A R : Type) (q : ℕ) where
  plan : X → R → Schedule A
  read : X → R → List Bool → Bool
  bound : ∀ x r, (plan x r).cost ≤ q

def Strategy.verifier (P : Strategy X A R q) : Verifier X A R q where
  accept x r w := P.read x r ((P.plan x r).answers w)
  budget x r := (Schedule.computes_iff _).mpr ⟨P.plan x r, P.bound x r, P.read x r, fun _ => rfl⟩

/-- Existence of a strategy is distinct from being given its implementation. -/
theorem Verifier.strategy_exists (V : Verifier X A R q) :
    ∃ P : Strategy X A R q, P.verifier.accept = V.accept := by
  choose plan small decode using fun x r => (Schedule.computes_iff _).mp (V.budget x r)
  choose read exactRead using decode
  exact ⟨⟨plan, read, small⟩, funext fun x => funext fun r => funext (exactRead x r)⟩

end DeltaCircuit.Interactive.PCP
