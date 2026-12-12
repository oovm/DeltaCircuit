import DeltaCircuitInteractive.PCPEnumeration

namespace DeltaCircuit.Interactive.PCP

variable {A : Type} [DecidableEq A]

/-- The same test detects both a contradiction within a log and a
disagreement between two logs. -/
def clash (t u : Log A) : Bool :=
  t.any fun a => u.any fun b => decide (a.1 = b.1 ∧ a.2 ≠ b.2)

theorem clash_iff {t u : Log A} :
    clash t u = true ↔ ∃ a ∈ t, ∃ b ∈ u, a.1 = b.1 ∧ a.2 ≠ b.2 := by
  simp only [clash, List.any_eq_true, decide_eq_true_eq]

theorem clash_symm {t u : Log A} (h : clash t u = true) : clash u t = true := by
  obtain ⟨a, ha, b, hb, eq, ne⟩ := clash_iff.mp h
  exact clash_iff.mpr ⟨b, hb, a, ha, eq.symm, ne.symm⟩

theorem no_clash {t u : Log A} {w : A → Bool} (ht : Matches w t) (hu : Matches w u) :
    clash t u = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨a, ha, b, hb, eq, ne⟩ := clash_iff.mp h
  exact ne ((ht a ha).symm.trans ((congrArg w eq).trans (hu b hb)))

/-- Read the positive entries, defaulting to false outside the support. -/
def table (t : Log A) (i : A) : Bool := decide ((i, true) ∈ t)

theorem table_matches {t : Log A} (ok : clash t t = false) : Matches (table t) t := by
  rintro ⟨i, b⟩ hb
  cases b with
  | true => exact decide_eq_true hb
  | false =>
    apply decide_eq_false
    intro ht
    have bad : clash t t = true := clash_iff.mpr
      ⟨(i, true), ht, (i, false), hb, rfl, Ne.symm Bool.false_ne_true⟩
    exact Bool.false_ne_true (ok.symm.trans bad)

theorem realizable_iff {p : Schedule A} {t : Log A} (ht : t ∈ p.logs) :
    clash t t = false ↔ ∃ w, p.play w = t := by
  constructor
  · exact fun ok => ⟨table t, (Schedule.replay ht _).mp (table_matches ok)⟩
  · rintro ⟨w, rfl⟩
    exact no_clash (p.play_matches w) (p.play_matches w)

end DeltaCircuit.Interactive.PCP
