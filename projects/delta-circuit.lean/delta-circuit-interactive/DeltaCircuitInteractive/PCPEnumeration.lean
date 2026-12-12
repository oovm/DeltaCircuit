import DeltaCircuitInteractive.PCPSchedule

namespace DeltaCircuit.Interactive.PCP

variable {A : Type}

/-- The entire log must agree with one table, including repeated reads. -/
def Matches (w : A → Bool) (t : Log A) : Prop := ∀ a ∈ t, w a.1 = a.2

namespace Schedule

def branch (next : List Bool → A) (b : Bool) (t : Log A) : Log A :=
  (next (t.map Prod.snd), b) :: t

/-- Enumerate without querying the proof or assuming distinct addresses. -/
def logs : Schedule A → List (Log A)
  | .start => [[]]
  | .ask p next =>
    let ts := p.logs
    ts.map (branch next false) ++ ts.map (branch next true)

theorem logs_length (p : Schedule A) : p.logs.length = 2^p.cost := by
  induction p with
  | start => rfl
  | ask p next ih => simp [logs, ih, cost, pow_succ, Nat.mul_two]

theorem mem_ask {p : Schedule A} {next : List Bool → A} {t : Log A} :
    t ∈ (p.ask next).logs ↔ ∃ u ∈ p.logs, ∃ b, t = branch next b u := by
  simp only [logs, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨u, hu, false, rfl⟩
    · exact ⟨u, hu, true, rfl⟩
  · rintro ⟨u, hu, b, rfl⟩
    cases b
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨u, hu, rfl⟩

theorem log_length {p : Schedule A} {t : Log A} (ht : t ∈ p.logs) :
    t.length = p.cost := by
  induction p generalizing t with
  | start => simp [logs] at ht; subst t; rfl
  | ask p next ih =>
    obtain ⟨u, hu, b, rfl⟩ := mem_ask.mp ht
    exact congrArg Nat.succ (ih hu)

theorem play_mem (p : Schedule A) (w : A → Bool) : p.play w ∈ p.logs := by
  induction p with
  | start => simp [logs, play]
  | ask p next ih => exact mem_ask.mpr ⟨_, ih, w (next (p.answers w)), rfl⟩

theorem play_matches (p : Schedule A) (w : A → Bool) : Matches w (p.play w) := by
  induction p with
  | start => simp [Matches, play]
  | ask p next ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · rfl
    · exact ih a h

theorem replay {p : Schedule A} {t : Log A} (ht : t ∈ p.logs) (w : A → Bool) :
    Matches w t ↔ p.play w = t := by
  refine ⟨?_, fun eq => eq ▸ p.play_matches w⟩
  induction p generalizing t with
  | start =>
    simp [logs] at ht
    subst t
    exact fun _ => rfl
  | ask p next ih =>
    obtain ⟨u, hu, b, rfl⟩ := mem_ask.mp ht
    intro h
    have tail := ih hu fun a ha => h a (List.mem_cons_of_mem _ ha)
    have head : w (next (u.map Prod.snd)) = b := h _ List.mem_cons_self
    simp only [play, branch, tail, head]

end Schedule

end DeltaCircuit.Interactive.PCP
