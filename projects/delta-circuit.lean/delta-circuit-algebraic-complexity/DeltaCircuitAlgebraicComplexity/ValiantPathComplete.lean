import DeltaCircuitAlgebraicComplexity.ValiantPath

/-! A layer is programmable by simple projections. Slot zero retains one;
each charged branching step consumes one additional slot. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Path
open MvPolynomial

variable {K σ I : Type} [Field K] [Fintype I]

def Reads (v : I → MvPolynomial σ K) (p : MvPolynomial σ K) : Prop :=
  ∃ w : I → Fin 4 → MvPolynomial σ K, (∀ i a, Atom (w i a)) ∧
    ∑ i, term (v i) (w i) = p

private theorem zero_atom : Atom (0 : MvPolynomial σ K) := .inl ⟨0, by simp⟩
private theorem one_atom : Atom (1 : MvPolynomial σ K) := .inl ⟨1, by simp⟩

variable {v : I → MvPolynomial σ K}

private theorem pair_read (i j : I) {a b c : MvPolynomial σ K}
    (ha : Atom a) (hb : Atom b) (hc : Atom c) (minus : Bool) :
    Reads v (if minus then v i * a * b - v j * c else v i * a * b + v j * c) := by
  classical
  let w : I → Fin 4 → MvPolynomial σ K := fun r l =>
    if l = 0 then (if r = i then a else 0)
    else if l = 1 then b
    else if l = 2 then (if minus then 0 else if r = j then c else 0)
    else if minus then (if r = j then c else 0) else 0
  refine ⟨w, ?_, ?_⟩
  · intro r l
    unfold w
    split_ifs <;> first | exact ha | exact hb | exact hc | exact zero_atom
  · cases minus <;>
      simp [w, term, mul_ite, ite_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem read_single (i : I) {a b : MvPolynomial σ K} (ha : Atom a) (hb : Atom b) :
    Reads v (v i * a * b) := by
  simpa using pair_read (v := v) i i ha hb zero_atom false

theorem read_slot (i : I) : Reads v (v i) := by
  simpa using read_single (v := v) i one_atom one_atom

theorem append_layer {d : ℕ} (u : Labels I d → MvPolynomial σ K) (hu : Simple u)
    (y : I → MvPolynomial σ K) (hy : ∀ j, Reads (states d u) (y j)) :
    ∃ w : Labels I (d+1) → MvPolynomial σ K, Simple w ∧ states (d+1) w = y := by
  choose f hf out using hy
  let w : Labels I (d+1) → MvPolynomial σ K := fun z =>
    Fin.cases (f z.2.2.1 z.2.1 z.2.2.2) (fun l => u (l,z.2)) z.1
  refine ⟨w, ?_, ?_⟩
  · rintro ⟨l, e⟩
    induction l using Fin.cases with
    | zero => exact hf _ _ _
    | succ l => exact hu (l,e)
  · funext j
    simpa only [states, advance, w, Fin.cases_succ, Fin.cases_zero, Prod.mk.eta] using out j

private theorem ones (I : Type) [Fintype I] (d : ℕ) :
    ∃ u : Labels I d → MvPolynomial σ K, Simple u ∧ states d u = fun _ => 1 := by
  induction d with
  | zero => exact ⟨fun z => z.1.elim0, fun z => z.1.elim0, rfl⟩
  | succ d ih =>
    obtain ⟨u, hu, eq⟩ := ih
    exact append_layer u hu _ (fun j => by rw [eq]; exact read_slot j)

variable {N n : ℕ} {S : Pool σ K}
abbrev Slots (N : ℕ) := Fin (N+1)

/-- The prefix of length n+1 holds one and every charged wire; free
inputs need not fit in the state vector. -/
structure Holds (S : Pool σ K) (n : ℕ) (v : Slots N → MvPolynomial σ K) : Prop where
  unit : v 0 = 1
  slot : ∀ p ∈ S, ∃ i : Slots N, i.val ≤ n ∧ ∃ a, Atom a ∧ v i * a = p

private theorem read_step {v : Slots N → MvPolynomial σ K} (h : Holds S n v)
    {T : Pool σ K} {k} (e : Step .branch S k T) :
    ∃ p, Reads v p ∧ T = insert p S ∧ k = 1 := by
  cases e with
  | add x y =>
    obtain ⟨i, _, a, ha, rfl⟩ := h.slot _ x
    obtain ⟨j, _, b, hb, rfl⟩ := h.slot _ y
    exact ⟨_, by simpa using pair_read (v := v) i j ha one_atom hb false, rfl, rfl⟩
  | sub x y =>
    obtain ⟨i, _, a, ha, rfl⟩ := h.slot _ x
    obtain ⟨j, _, b, hb, rfl⟩ := h.slot _ y
    exact ⟨_, by simpa using pair_read (v := v) i j ha one_atom hb true, rfl, rfl⟩
  | mul x _ ok =>
    obtain ⟨i, _, a, ha, rfl⟩ := h.slot _ x
    exact ⟨_, read_single i ha (ok.resolve_left (by intro he; cases he)), rfl, rfl⟩

theorem pack (run : Run S n) (hn : n ≤ N) (d : ℕ) (hd : n ≤ d) :
    ∃ u : Labels (Slots N) d → MvPolynomial σ K, Simple u ∧ Holds S n (states d u) := by
  induction run generalizing d with
  | initial =>
    obtain ⟨u, hu, eq⟩ := ones (K := K) (σ := σ) (Slots N) d
    refine ⟨u, hu, ?_⟩
    rw [eq]
    exact ⟨rfl, fun p hp => ⟨0, le_rfl, p, hp, one_mul _⟩⟩
  | @extend S T m k prev e ih =>
    have hk : k = 1 := by cases e <;> rfl
    subst k
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨u, hu, h⟩ := ih (by omega) d (by omega)
      obtain ⟨p, read, rfl, _⟩ := read_step h e
      let fresh : Slots N := ⟨m+1, by omega⟩
      let y := fun i => if i = fresh then p else states d u i
      have all (i) : Reads (states d u) (y i) := by
        unfold y
        split
        · exact read
        · exact read_slot i
      obtain ⟨w, hw, eq⟩ := append_layer u hu y all
      refine ⟨w, hw, ?_⟩
      rw [eq]
      have old (i : Slots N) (hi : i.val ≤ m) : y i = states d u i := by
        have ne : i ≠ fresh := fun h => by subst i; simp [fresh] at hi
        simp [y, ne]
      constructor
      · rw [old 0 (Nat.zero_le _), h.unit]
      · intro q hq
        rcases Set.mem_insert_iff.mp hq with rfl | hq
        · exact ⟨fresh, le_rfl, 1, one_atom, by simp [y]⟩
        · obtain ⟨i, hi, a, ha, eq⟩ := h.slot _ hq
          exact ⟨i, by omega, a, ha, by rw [old i hi, eq]⟩

theorem universal_projection {p : MvPolynomial σ K} (h : Computes .branch p N) :
    ∃ f : Vars N → MvPolynomial σ K, Simple f ∧ bind₁ f (universal K N) = p := by
  obtain ⟨S, n, run, hp, le⟩ := h
  obtain ⟨u, hu, holds⟩ := pack run le N le
  obtain ⟨i, _, a, ha, eq⟩ := holds.slot _ hp
  have read : Reads (states N u) p := by
    rw [← eq]
    simpa using read_single (v := states N u) i ha one_atom
  obtain ⟨f, hf, out⟩ := append_layer u hu (fun _ => p) (fun _ => read)
  refine ⟨f, hf, ?_⟩
  unfold universal
  rw [project_states]
  simp only [bind₁_X_right]
  exact congrFun out 0

theorem project_formula {p : MvPolynomial σ K} {s : ℕ}
    (h : Computes .branch p N) (hf : Formula (universal K N) s) : Formula p s := by
  obtain ⟨f, simple, eq⟩ := universal_projection h
  obtain ⟨m, tr, le⟩ := hf
  exact ⟨m, eq ▸ tr.project simple, le⟩

theorem collapse (h : family K ∈ VF K) : VBP K ⊆ VF K := by
  obtain ⟨_, a, d, small⟩ := h
  rintro p ⟨adm, b, k, program⟩
  refine ⟨adm, a*(b+1)^d, k*d, fun n => ?_⟩
  obtain ⟨m, tr, le⟩ := project_formula (program n) (small _)
  refine ⟨m, tr, le.trans ?_⟩
  have inc : b * (n+1)^k + 1 ≤ (b+1) * (n+1)^k := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ (Nat.succ_pos _)) _
  rw [Nat.mul_assoc, Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left inc _)

/-- No restriction on the shape of the candidate formula. -/
theorem separation_iff (K : Type) [Field K] :
    VF K ⊂ VBP K ↔ family K ∉ VF K := by
  constructor
  · exact fun h small => h.2 (collapse small)
  · exact fun lower => ⟨vf_subset_vbp, fun back => lower (back (family_in_vbp K))⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Path
