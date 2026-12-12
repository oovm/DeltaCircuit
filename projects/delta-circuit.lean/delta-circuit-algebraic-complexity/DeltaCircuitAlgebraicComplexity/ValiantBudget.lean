import DeltaCircuit.BudgetWitness
import DeltaCircuitAlgebraicComplexity.ValiantResponse

/-!
Three resource measures on commutative formal polynomials. A formula pays for
each occurrence. A branching program shares suffixes but can only extend by
an atom. A circuit can multiply two arbitrary available values.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial

variable {σ τ K : Type} [Field K]

def Atom (p : MvPolynomial σ K) : Prop :=
  (∃ c, p = C c) ∨ (∃ i, p = X i)

inductive Tree : MvPolynomial σ K → ℕ → Prop where
  | leaf {p} (h : Atom p) : Tree p 0
  | add {p q i j} : Tree p i → Tree q j → Tree (p + q) (i+j+1)
  | sub {p q i j} : Tree p i → Tree q j → Tree (p - q) (i+j+1)
  | mul {p q i j} : Tree p i → Tree q j → Tree (p * q) (i+j+1)

def Formula (p : MvPolynomial σ K) (s : ℕ) : Prop := ∃ n, Tree p n ∧ n ≤ s

inductive Mode where
  | branch
  | circuit

abbrev Pool (σ K : Type) [Field K] := Set (MvPolynomial σ K)

inductive Step (m : Mode) : Pool σ K → ℕ → Pool σ K → Prop where
  | add {S : Pool σ K} {p q} (h : p ∈ S) (k : q ∈ S) : Step m S 1 (insert (p+q) S)
  | sub {S : Pool σ K} {p q} (h : p ∈ S) (k : q ∈ S) : Step m S 1 (insert (p-q) S)
  | mul {S : Pool σ K} {p q} (h : p ∈ S) (k : q ∈ S) (ok : m = .circuit ∨ Atom q) :
      Step m S 1 (insert (p*q) S)

def Computes (m : Mode) (p : MvPolynomial σ K) (s : ℕ) : Prop :=
  Budget.Achievable (Step m) {q | Atom q} (fun S => p ∈ S) s

theorem Atom.project {u : σ → MvPolynomial τ K} (hu : Simple u)
    {p : MvPolynomial σ K} (hp : Atom p) : Atom (bind₁ u p) := by
  rcases hp with ⟨c, rfl⟩ | ⟨i, rfl⟩
  · exact .inl ⟨c, bind₁_C_right _ _⟩
  · rw [bind₁_X_right]
    exact hu i

theorem Tree.project {u : σ → MvPolynomial τ K} (hu : Simple u)
    {p : MvPolynomial σ K} {n : ℕ} (h : Tree p n) : Tree (bind₁ u p) n := by
  induction h with
  | leaf h => exact .leaf (h.project hu)
  | add _ _ ih jh => rw [map_add]; exact .add ih jh
  | sub _ _ ih jh => rw [map_sub]; exact .sub ih jh
  | mul _ _ ih jh => rw [map_mul]; exact .mul ih jh

/-- Compile a tree with an arbitrary already computed multiplier.
At a product the second subtree starts at the first one's exit. -/
theorem Tree.thread {p : MvPolynomial σ K} {n : ℕ} (h : Tree p n)
    {S : Pool σ K} {b : ℕ} (run : Budget.Run (Step .branch) {q | Atom q} S b)
    (base : ∀ q, Atom q → q ∈ S) {x} (hx : x ∈ S) :
    ∃ T j, Budget.Run (Step .branch) {q | Atom q} T j ∧ S ⊆ T ∧ x*p ∈ T ∧
      j ≤ b + 2*n + 1 := by
  induction h generalizing S b x with
  | @leaf p hp =>
    exact ⟨_, _, run.extend (.mul hx (base p hp) (.inr hp)), Set.subset_insert ..,
      Set.mem_insert .., by omega⟩
  | add _ _ ih jh =>
    obtain ⟨T, _, rt, st, a, ca⟩ := ih run base hx
    obtain ⟨U, _, ru, tu, z, cz⟩ := jh rt (fun q hq => st (base q hq)) (st hx)
    rw [mul_add]
    exact ⟨_, _, ru.extend (.add (tu a) z), (st.trans tu).trans (Set.subset_insert ..),
      Set.mem_insert .., by omega⟩
  | sub _ _ ih jh =>
    obtain ⟨T, _, rt, st, a, ca⟩ := ih run base hx
    obtain ⟨U, _, ru, tu, z, cz⟩ := jh rt (fun q hq => st (base q hq)) (st hx)
    rw [mul_sub]
    exact ⟨_, _, ru.extend (.sub (tu a) z), (st.trans tu).trans (Set.subset_insert ..),
      Set.mem_insert .., by omega⟩
  | mul _ _ ih jh =>
    obtain ⟨T, _, rt, st, a, ca⟩ := ih run base hx
    obtain ⟨U, _, ru, tu, z, cz⟩ := jh rt (fun q hq => st (base q hq)) a
    rw [← mul_assoc]
    exact ⟨_, _, ru, st.trans tu, z, by omega⟩

theorem Formula.toBranch {p : MvPolynomial σ K} {s} (h : Formula p s) :
    Computes .branch p (2*s+1) := by
  obtain ⟨_, t, le⟩ := h
  have one : Atom (1 : MvPolynomial σ K) := .inl ⟨1, by simp⟩
  obtain ⟨T, j, run, _, out, cost⟩ := t.thread .initial (fun _ h => h) one
  rw [one_mul] at out
  exact ⟨T, j, run, out, by omega⟩

theorem branch_to_circuit {p : MvPolynomial σ K} {s} (h : Computes .branch p s) :
    Computes .circuit p s := by
  obtain ⟨S, n, run, out, le⟩ := h
  refine ⟨S, n, ?_, out, le⟩
  clear out le
  induction run with
  | initial => exact .initial
  | extend _ e ih =>
    cases e with
    | add a b => exact ih.extend (.add a b)
    | sub a b => exact ih.extend (.sub a b)
    | mul a b _ => exact ih.extend (.mul a b (.inl rfl))

/-- Include all atoms of the target in the simulated pool, even for a
projection whose image misses some of the target variables. -/
theorem Computes.project {m : Mode} {p : MvPolynomial σ K} {s} (h : Computes m p s)
    {u : σ → MvPolynomial τ K} (hu : Simple u) : Computes m (bind₁ u p) s := by
  obtain ⟨S, n, run, out, le⟩ := h
  let view (T : Pool σ K) : Pool τ K := bind₁ u '' T ∪ {q | Atom q}
  have keep {T : Pool σ K} {x} (hx : x ∈ T) : bind₁ u x ∈ view T := .inl ⟨x, hx, rfl⟩
  have ins (T : Pool σ K) (x) : view (insert x T) = insert (bind₁ u x) (view T) := by
    unfold view
    rw [Set.image_insert_eq, Set.insert_union]
  refine ⟨view S, n, ?_, keep out, le⟩
  clear out le
  induction run with
  | initial =>
    have sub : bind₁ u '' {q | Atom q} ⊆ {q | Atom q} := by
      rintro _ ⟨a, ha, rfl⟩
      exact Atom.project hu ha
    unfold view
    rw [Set.union_eq_right.mpr sub]
    exact .initial
  | extend _ e ih =>
    cases e with
    | add a b => rw [ins, map_add]; exact ih.extend (.add (keep a) (keep b))
    | sub a b => rw [ins, map_sub]; exact ih.extend (.sub (keep a) (keep b))
    | mul a b ok =>
      rw [ins, map_mul]
      exact ih.extend (.mul (keep a) (keep b) (ok.imp_right (Atom.project hu)))

theorem Computes.scale {m : Mode} {p : MvPolynomial σ K} {s} (h : Computes m p s)
    (a : K) : Computes m (p * C a) (s+1) := by
  obtain ⟨S, n, run, out, le⟩ := h
  have ha : Atom (C a : MvPolynomial σ K) := .inl ⟨a, rfl⟩
  have hc : C a ∈ S := by
    clear out le
    induction run with
    | initial => exact ha
    | extend _ e ih => cases e <;> exact Set.mem_insert_of_mem _ ih
  exact ⟨_, _, run.extend (.mul out hc (.inr ha)), Set.mem_insert .., by omega⟩

private theorem undo {p : MvPolynomial σ K} {c : K} (hc : c ≠ 0) :
    C c * p * C c⁻¹ = p := by
  rw [mul_comm (C c), mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, mul_one]

variable [Fintype σ] {p : MvPolynomial σ K} {v : Pair (Pair σ) → K} {s : ℕ}

theorem formula_of_response (hp : eval (0 : σ → K) p = 0) (hv : v ≠ 0)
    (h : Formula (response (double (probe p)) v) s) : Formula p (s+1) := by
  obtain ⟨u, c, hu, hc, eq⟩ := every_response_projects p hp v hv
  obtain ⟨n, tr, le⟩ := h
  have ht := (tr.project hu).mul (.leaf (.inl ⟨c⁻¹, rfl⟩))
  rw [eq, undo hc] at ht
  exact ⟨_, ht, by omega⟩

theorem computes_of_response {m : Mode} (hp : eval (0 : σ → K) p = 0) (hv : v ≠ 0)
    (h : Computes m (response (double (probe p)) v) s) : Computes m p (s+1) := by
  obtain ⟨u, c, hu, hc, eq⟩ := every_response_projects p hp v hv
  have ht := (h.project hu).scale c⁻¹
  rw [eq, undo hc] at ht
  exact ht

end DeltaCircuit.AlgebraicComplexity.Valiant
