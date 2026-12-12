import DeltaCircuitAlgebraicComplexity.ValiantPathComplete

/-! Multiplying two available outputs is forbidden in a branching program.
Instead, replay the second computation from the output of the first. A
translated input can be replayed in at most three charged steps. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial

variable {K σ τ : Type} [Field K]

def Replay (p : MvPolynomial σ K) (s : ℕ) : Prop :=
  ∀ {S : Pool σ K} {b : ℕ}, Path.Run S b → ∀ {x}, x ∈ S →
    ∃ T j, Path.Run T j ∧ S ⊆ T ∧ x*p ∈ T ∧ j ≤ b+s

variable {p q : MvPolynomial σ K} {r s : ℕ}

theorem Replay.tree (h : Tree p r) (le : 2*r+1 ≤ s) : Replay p s := by
  intro S b run x hx
  obtain ⟨T, j, rt, st, out, cost⟩ := h.thread run (fun _ ha => Path.available run ha) hx
  exact ⟨T, j, rt, st, out, by omega⟩

theorem Replay.add (hp : Replay p r) (hq : Replay q s) : Replay (p+q) (r+s+1) := by
  intro S b run x hx
  obtain ⟨T, j, rt, st, a, ca⟩ := hp run hx
  obtain ⟨U, k, ru, tu, z, cz⟩ := hq rt (st hx)
  rw [mul_add]
  exact ⟨_, _, ru.extend (.add (tu a) z), (st.trans tu).trans (Set.subset_insert ..),
    Set.mem_insert .., by omega⟩

theorem Replay.sub (hp : Replay p r) (hq : Replay q s) : Replay (p-q) (r+s+1) := by
  intro S b run x hx
  obtain ⟨T, j, rt, st, a, ca⟩ := hp run hx
  obtain ⟨U, k, ru, tu, z, cz⟩ := hq rt (st hx)
  rw [mul_sub]
  exact ⟨_, _, ru.extend (.sub (tu a) z), (st.trans tu).trans (Set.subset_insert ..),
    Set.mem_insert .., by omega⟩

theorem Replay.mul (hp : Replay p r) (hq : Replay q s) : Replay (p*q) (r+s) := by
  intro S b run x hx
  obtain ⟨T, j, rt, st, a, ca⟩ := hp run hx
  obtain ⟨U, k, ru, tu, z, cz⟩ := hq rt a
  rw [← mul_assoc]
  exact ⟨_, _, ru, st.trans tu, z, by omega⟩

theorem Replay.computes (h : Replay p s) : Computes .branch p s := by
  have one : Atom (1 : MvPolynomial σ K) := .inl ⟨1, by simp⟩
  obtain ⟨T, j, rt, _, out, le⟩ := h .initial one
  rw [one_mul] at out
  exact ⟨_, _, rt, out, by omega⟩

def Cheap (f : σ → MvPolynomial τ K) : Prop := ∀ i, Formula (f i) 1

variable {f : σ → MvPolynomial τ K}

theorem Cheap.atom (hf : Cheap f) (hp : Atom p) : Replay (bind₁ f p) 3 := by
  rcases hp with ⟨c, rfl⟩ | ⟨i, rfl⟩
  · rw [bind₁_C_right]
    exact Replay.tree (.leaf (.inl ⟨_, rfl⟩)) (by decide)
  · rw [bind₁_X_right]
    obtain ⟨_, tr, le⟩ := hf i
    exact Replay.tree tr (by omega)

private def Saved (f : σ → MvPolynomial τ K) (x : MvPolynomial τ K)
    (S : Pool σ K) (T : Pool τ K) :=
  x ∈ T ∧ ∀ a ∈ S, Atom a ∨ x * bind₁ f a ∈ T

private theorem fetch {x : MvPolynomial τ K} {T : Pool τ K} {b : ℕ}
    (hf : Cheap f) (run : Path.Run T b) (hx : x ∈ T) (h : Atom p ∨ x * bind₁ f p ∈ T) :
    ∃ U j, Path.Run U j ∧ T ⊆ U ∧ x * bind₁ f p ∈ U ∧ j ≤ b+3 := by
  rcases h with ha | hm
  · exact hf.atom ha run hx
  · exact ⟨T, b, run, Set.Subset.rfl, hm, by omega⟩

private theorem save {x : MvPolynomial τ K} {T U : Pool τ K} {S : Pool σ K}
    (h : Saved f x S T) (inc : T ⊆ U) (out : x * bind₁ f p ∈ U) :
    Saved f x (insert p S) U := by
  refine ⟨inc h.1, fun q hq => ?_⟩
  rcases Set.mem_insert_iff.mp hq with rfl | old
  · exact .inr out
  · exact (h.2 q old).imp_right (@inc _)

private theorem replay_run {S : Pool σ K} {n : ℕ} (prog : Path.Run S n)
    (hf : Cheap f) {T : Pool τ K} {b} (run : Path.Run T b) {x} (hx : x ∈ T) :
    ∃ U j, Path.Run U j ∧ T ⊆ U ∧ Saved f x S U ∧ j ≤ b + 7*n := by
  induction prog with
  | initial => exact ⟨T, b, run, Set.Subset.rfl, ⟨hx, fun _ a => .inl a⟩, by omega⟩
  | extend _ e ih =>
    obtain ⟨U, j, ru, tu, h, cj⟩ := ih
    cases e with
    | add a z =>
      obtain ⟨V, k, rv, uv, ya, ck⟩ := fetch hf ru h.1 (h.2 _ a)
      obtain ⟨W, l, rw₁, vw, yz, cl⟩ := fetch hf rv (uv h.1) ((h.2 _ z).imp_right (@uv _))
      refine ⟨_, _, rw₁.extend (.add (vw ya) yz),
        ((tu.trans uv).trans vw).trans (Set.subset_insert ..),
        save h ((uv.trans vw).trans (Set.subset_insert ..)) ?_, by omega⟩
      rw [map_add, mul_add]
      exact Set.mem_insert ..
    | sub a z =>
      obtain ⟨V, k, rv, uv, ya, ck⟩ := fetch hf ru h.1 (h.2 _ a)
      obtain ⟨W, l, rw₁, vw, yz, cl⟩ := fetch hf rv (uv h.1) ((h.2 _ z).imp_right (@uv _))
      refine ⟨_, _, rw₁.extend (.sub (vw ya) yz),
        ((tu.trans uv).trans vw).trans (Set.subset_insert ..),
        save h ((uv.trans vw).trans (Set.subset_insert ..)) ?_, by omega⟩
      rw [map_sub, mul_sub]
      exact Set.mem_insert ..
    | mul a _ ok =>
      obtain ⟨V, k, rv, uv, ya, ck⟩ := fetch hf ru h.1 (h.2 _ a)
      have ha := ok.resolve_left (by intro eq; cases eq)
      obtain ⟨W, l, rw₁, vw, yz, cl⟩ := hf.atom ha rv ya
      refine ⟨_, _, rw₁, (tu.trans uv).trans vw, save h (uv.trans vw) ?_, by omega⟩
      rw [map_mul, ← mul_assoc]
      exact yz

theorem replay_bind (h : Computes .branch p s) (hf : Cheap f) :
    Replay (bind₁ f p) (7*s+3) := by
  obtain ⟨S, n, prog, hp, le⟩ := h
  intro T b run x hx
  obtain ⟨U, j, ru, tu, saved, cost⟩ := replay_run prog hf run hx
  obtain ⟨V, k, rv, uv, out, ck⟩ := fetch hf ru saved.1 (saved.2 _ hp)
  exact ⟨V, k, rv, tu.trans uv, out, by omega⟩

end DeltaCircuit.AlgebraicComplexity.Valiant
