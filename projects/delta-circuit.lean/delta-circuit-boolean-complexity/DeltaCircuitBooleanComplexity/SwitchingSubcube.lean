import DeltaCircuitBooleanComplexity.SwitchingNormalForm

namespace DeltaCircuit.BooleanComplexity

variable {n m w d : Nat}

/-- The invariant used at every round, shared by parity and its negation. -/
def FlipsEveryBit (f : BooleanFn n) : Prop :=
  ∀ x i, f (flipInput x i) = !(f x)

namespace DecisionTree

def rename (a : Fin n → Fin m) : DecisionTree n → DecisionTree m
  | .leaf b => .leaf b
  | .node i l r => .node (a i) (l.rename a) (r.rename a)

@[simp] theorem rename_height (T : DecisionTree n) (a : Fin n → Fin m) :
    (T.rename a).height = T.height := by
  induction T <;> simp_all [rename]

theorem rename_eval (T : DecisionTree n) (a : Fin n → Fin m) (x : Fin m → Bool) :
    (T.rename a).evaluate x = T.evaluate (x ∘ a) := by
  induction T <;> simp_all [rename]

end DecisionTree

/-- A free-coordinate numbering may be arbitrary outside the free set. -/
theorem oriented_free_coordinates (ρ : CanonicalFamily n m) (pos : 0 < m) :
    ∃ a : Fin n → Fin m, ∀ i : Fin m, ∃ j ∈ ρ.val.free,
      (∀ x : Fin m → Bool, ρ.val.extend (x ∘ a) j = x i) ∧ ∀ x : Fin m → Bool,
      ρ.val.extend (flipInput x i ∘ a) = flipInput (ρ.val.extend (x ∘ a)) j := by
  classical
  let e : ↥ρ.val.free ≃ Fin m := Finset.equivFinOfCardEq ρ.property.2
  let a := fun j : Fin n => if h : j ∈ ρ.val.free then e ⟨j, h⟩ else ⟨0, pos⟩
  refine ⟨a, fun i => ⟨(e.symm i).val, (e.symm i).property, ?_, ?_⟩⟩
  · intro x
    simp [RandomRestriction.extend, a, (e.symm i).property]
  intro x
  funext k
  by_cases hk : k ∈ ρ.val.free
  · have eq : e ⟨k, hk⟩ = i ↔ k = (e.symm i).val := by
      rw [Equiv.apply_eq_iff_eq_symm_apply, Subtype.ext_iff]
    simp [RandomRestriction.extend, flipInput, a, hk, eq]
  · have ne : k ≠ (e.symm i).val := by
      intro h
      exact hk (h.symm ▸ (e.symm i).property)
    simp [RandomRestriction.extend, flipInput, hk, ne]

theorem free_coordinates (ρ : CanonicalFamily n m) (pos : 0 < m) :
    ∃ a : Fin n → Fin m, ∀ i : Fin m, ∃ j ∈ ρ.val.free, ∀ x : Fin m → Bool,
      ρ.val.extend (flipInput x i ∘ a) = flipInput (ρ.val.extend (x ∘ a)) j := by
  obtain ⟨a, coords⟩ := oriented_free_coordinates ρ pos
  refine ⟨a, fun i => ?_⟩
  obtain ⟨j, hj, _, h⟩ := coords i
  exact ⟨j, hj, h⟩

/-- Each free input follows an oriented edge of the original cube.
The original coordinate is fixed independently of the input assignment. -/
def IsFace (E : (Fin m → Bool) → (Fin n → Bool)) : Prop :=
  ∀ i : Fin m, ∃ j : Fin n, (∀ x, E x j = x i) ∧
    ∀ x, E (flipInput x i) = flipInput (E x) j

theorem IsFace.identity : IsFace (id : (Fin n → Bool) → (Fin n → Bool)) :=
  fun i => ⟨i, fun _ => rfl, fun _ => rfl⟩

theorem IsFace.comp {k : Nat} {E : (Fin m → Bool) → (Fin n → Bool)}
    {R : (Fin k → Bool) → (Fin m → Bool)} (hE : IsFace E) (hR : IsFace R) :
    IsFace (E ∘ R) := by
  intro i
  obtain ⟨j, valR, flipR⟩ := hR i
  obtain ⟨l, valE, flipE⟩ := hE j
  exact ⟨l, fun x => (valE (R x)).trans (valR x),
    fun x => (congrArg E (flipR x)).trans (flipE (R x))⟩

theorem IsFace.preserves {E : (Fin m → Bool) → (Fin n → Bool)} (face : IsFace E)
    (f : BooleanFn n) (flips : FlipsEveryBit f) : FlipsEveryBit (f ∘ E) := by
  intro x i
  obtain ⟨j, _, h⟩ := face i
  simp only [Function.comp_apply, h x, flips _ j]

/-- An AND layer is handled by switching the DNF for its negation. -/
def Switchable (w : Nat) (f : BooleanFn n) : Prop :=
  Narrow w f ∨ Narrow w (fun x => !f x)

theorem Switchable.witness {f : BooleanFn n} (h : Switchable w f) :
    ∃ D : Dnf n, (∀ t ∈ D, t.length ≤ w) ∧ D.TermsNodup ∧
      ∀ (ρ : RandomRestriction n) (a : Fin n → Fin m),
        ¬ D.IsBad ρ d → HasTree (d - 1) (fun x => f (ρ.extend (x ∘ a))) := by
  have fromDnf (g : BooleanFn n) (D : Dnf n) (eq : ∀ x, D.evaluate x = g x)
      (ρ : RandomRestriction n) (a : Fin n → Fin m) (good : ¬ D.IsBad ρ d) :
      HasTree (d - 1) (fun x => g (ρ.extend (x ∘ a))) := by
    let T := DecisionTree.fullTree (Dnf.restrict ρ D)
    have short : T.height < d := Nat.lt_of_not_ge good
    refine ⟨T.rename a, by rw [DecisionTree.rename_height]; omega, ?_⟩
    intro x
    rw [DecisionTree.rename_eval, DecisionTree.fullTree_evaluate, Dnf.restrict_evaluate, eq]
  rcases h with ⟨D, width, distinct, eq⟩ | ⟨D, width, distinct, eq⟩
  · exact ⟨D, width, distinct, fromDnf _ D eq⟩
  · refine ⟨D, width, distinct, fun ρ a good => ?_⟩
    simpa only [Bool.not_not] using (fromDnf _ D eq ρ a good).neg

/-- One restriction reduces an entire signed layer to trees on exactly m inputs.
The same embedding preserves every fully sensitive target simultaneously. -/
theorem switch_face {ι : Type} [Fintype ι] (fs : ι → BooleanFn n)
    (small : ∀ i, Switchable w (fs i)) (pos : 0 < m) (hd : d ≤ m) (hn : m < n)
    (budget : Fintype.card ι * (8 * w * m) ^ d < (n - m) ^ d) :
    ∃ E : (Fin m → Bool) → (Fin n → Bool),
      (∀ i, HasTree (d - 1) (fs i ∘ E)) ∧
      IsFace E := by
  choose D width distinct recover using fun i => (small i).witness (m := m) (d := d)
  obtain ⟨ρ, good⟩ := exists_good_layer D width distinct hd hn budget
  obtain ⟨a, coords⟩ := oriented_free_coordinates ρ pos
  refine ⟨fun x => ρ.val.extend (x ∘ a), fun i => recover i ρ.val a (good i), ?_⟩
  intro i
  obtain ⟨j, _, value, flip⟩ := coords i
  exact ⟨j, value, flip⟩

theorem switch_subcube {ι : Type} [Fintype ι] (fs : ι → BooleanFn n)
    (small : ∀ i, Switchable w (fs i)) (pos : 0 < m) (hd : d ≤ m) (hn : m < n)
    (budget : Fintype.card ι * (8 * w * m) ^ d < (n - m) ^ d) :
    ∃ E : (Fin m → Bool) → (Fin n → Bool),
      (∀ i, HasTree (d - 1) (fs i ∘ E)) ∧
      ∀ f : BooleanFn n, FlipsEveryBit f → FlipsEveryBit (f ∘ E) := by
  obtain ⟨E, trees, face⟩ := switch_face fs small pos hd hn budget
  exact ⟨E, trees, face.preserves⟩

end DeltaCircuit.BooleanComplexity
