import DeltaCircuitBooleanComplexity.SwitchingLemmaLayer

namespace DeltaCircuit.BooleanComplexity

abbrev BooleanFn (n : Nat) := (Fin n → Bool) → Bool

variable {n w : Nat}

/-- A width bound on an equivalent DNF, with no repeated index within any term. -/
def Narrow (w : Nat) (f : BooleanFn n) : Prop :=
  ∃ D : Dnf n, (∀ t ∈ D, t.length ≤ w) ∧ D.TermsNodup ∧ ∀ x, D.evaluate x = f x

theorem Narrow.zero (w : Nat) : Narrow w (fun _ : Fin n → Bool => false) :=
  ⟨[], by simp, by simp [Dnf.TermsNodup], fun _ => rfl⟩

theorem Narrow.or {f g : BooleanFn n} (hf : Narrow w f) (hg : Narrow w g) :
    Narrow w (fun x => f x || g x) := by
  obtain ⟨F, wf, nf, ef⟩ := hf
  obtain ⟨G, wg, ng, eg⟩ := hg
  refine ⟨F ++ G, ?_, ?_, fun x => by rw [Dnf.evaluate_append, ef, eg]⟩
  · exact fun t ht => (List.mem_append.mp ht).elim (wf t) (wg t)
  · exact fun t ht => (List.mem_append.mp ht).elim (nf t) (ng t)

/-- On a satisfiable term, one satisfying assignment fixes the sign of every
occurrence of each variable. An inconsistent term contributes no accepting row. -/
theorem Term.narrow (t : Term n) (bound : t.length ≤ w) : Narrow w t.evaluate := by
  classical
  by_cases sat : ∃ y, t.Holds y
  · obtain ⟨y, hy⟩ := sat
    let indices := (t.map Literal.index).toFinset
    let u : Term n := indices.toList.map fun i => ⟨i, y i⟩
    have unique : (u.map Literal.index).Nodup := by
      simpa [u, Function.comp_def] using indices.nodup_toList
    have short : u.length ≤ w := by
      simpa [u, indices] using le_trans (List.toFinset_card_le (t.map Literal.index))
        (by simpa using bound : (t.map Literal.index).length ≤ w)
    refine ⟨[u], by simpa using short, by simpa [Dnf.TermsNodup] using unique, ?_⟩
    intro x
    simp only [Dnf.evaluate_cons, Dnf.evaluate_nil, Bool.or_false]
    rw [Bool.eq_iff_iff, Term.evaluate_eq_true_iff, Term.evaluate_eq_true_iff]
    constructor
    · intro hu l hl
      have hi : l.index ∈ indices.toList := by
        exact Finset.mem_toList.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩))
      exact (hu ⟨l.index, y l.index⟩ (List.mem_map.mpr ⟨_, hi, rfl⟩)).trans (hy l hl)
    · intro ht l hl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_toList.mp hi))
      exact (ht a ha).trans (hy a ha).symm
  · have eq : t.evaluate = fun _ => false := by
      funext x
      cases h : t.evaluate x with
      | false => rfl
      | true => exact (sat ⟨x, (t.evaluate_eq_true_iff x).mp h⟩).elim
    rw [eq]
    exact Narrow.zero w

theorem Dnf.narrow (D : Dnf n) (width : ∀ t ∈ D, t.length ≤ w) : Narrow w D.evaluate := by
  induction D with
  | nil => exact Narrow.zero w
  | cons t rest ih =>
    exact (t.narrow (width t (by simp))).or
      (ih (fun u hu => width u (List.mem_cons_of_mem _ hu)))

namespace DecisionTree

def complement : DecisionTree n → DecisionTree n
  | .leaf b => .leaf (!b)
  | .node i l r => .node i l.complement r.complement

@[simp] theorem complement_height (T : DecisionTree n) : T.complement.height = T.height := by
  induction T <;> simp_all [complement]

@[simp] theorem complement_eval (T : DecisionTree n) (x : Fin n → Bool) :
    T.complement.evaluate x = !(T.evaluate x) := by
  induction T with
  | leaf => rfl
  | node i l r hl hr => cases h : x i <;> simp [complement, h, hl, hr]

theorem narrow (T : DecisionTree n) (bound : T.height ≤ w) : Narrow w T.evaluate := by
  have eq : T.toDnf.evaluate = T.evaluate := funext T.evaluate_toDnf
  rw [← eq]
  exact T.toDnf.narrow fun _ ht => le_trans (T.length_le_height_of_mem_toDnf ht) bound

end DecisionTree

/-- The polarity allows an AND gate to be switched by complementing its output. -/
def HasTree (w : Nat) (f : BooleanFn n) : Prop :=
  ∃ T : DecisionTree n, T.height ≤ w ∧ ∀ x, T.evaluate x = f x

theorem HasTree.neg {f : BooleanFn n} (h : HasTree w f) : HasTree w (fun x => !f x) := by
  obtain ⟨T, ht, he⟩ := h
  exact ⟨T.complement, by simpa using ht, fun x => by rw [T.complement_eval, he]⟩

theorem HasTree.narrow {f : BooleanFn n} (h : HasTree w f) : Narrow w f := by
  obtain ⟨T, ht, he⟩ := h
  rw [← funext he]
  exact T.narrow ht

end DeltaCircuit.BooleanComplexity
