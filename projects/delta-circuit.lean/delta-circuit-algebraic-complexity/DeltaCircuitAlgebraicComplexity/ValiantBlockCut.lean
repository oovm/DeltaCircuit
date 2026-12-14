import DeltaCircuitAlgebraicComplexity.ValiantFormulaSpines
import DeltaCircuitAlgebraicComplexity.ValiantChainCut

/-! Color a partition of a path by the first appearance of each block.
At least one additional edge crosses the cut for every new block. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.BlockCut
open Mixed Profile Finset
open scoped Classical

variable {A : Type}

/-- On encountering a new label, give it the color opposite its predecessor. -/
theorem color [DecidableEq A] (p : ℕ → A) (d : ℕ) :
    ∃ c : A → Bool, ((range (d+1)).image p).card ≤ (boundary (c ∘ p) d).card + 1 := by
  induction d with
  | zero => exact ⟨fun _ => false,by simp [boundary]⟩
  | succ d ih =>
    obtain ⟨c,hc⟩ := ih
    let S := (range (d+1)).image p
    rw [range_add_one,image_insert]
    by_cases old : p (d+1) ∈ S
    · refine ⟨c,?_⟩
      rw [insert_eq_of_mem old]
      apply hc.trans
      apply Nat.add_le_add_right
      exact card_le_card (filter_subset_filter _ (range_mono (Nat.le_succ d)))
    let f := Function.update c (p (d+1)) (!(c (p d)))
    have same (i : ℕ) (hi : i ≤ d) : f (p i) = c (p i) := by
      have ne : p i ≠ p (d+1) :=
        fun e => old (mem_image.mpr ⟨i,mem_range.mpr (by omega),e⟩)
      exact Function.update_of_ne ne _ _
    have inc : insert d (boundary (c ∘ p) d) ⊆ boundary (f ∘ p) (d+1) := by
      intro i hi
      rcases mem_insert.mp hi with rfl|m
      · apply mem_filter.mpr
        refine ⟨mem_range.mpr (by omega),?_⟩
        simp only [Function.comp_apply,same _ le_rfl]
        simp [f]
      · obtain ⟨hi,ne⟩ := mem_filter.mp m
        have lt := mem_range.mp hi
        refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
        simpa only [Function.comp_apply,same i (by omega),same (i+1) (by omega)] using ne
    have le := card_le_card inc
    rw [card_insert_of_notMem (by simp [boundary])] at le
    refine ⟨f,?_⟩
    rw [card_insert_of_notMem old]
    exact Nat.add_le_add_right (hc.trans le) 1

def Respects (c : ℕ → Bool) (blocks : List (List ℕ)) : Prop :=
  ∀ a ∈ blocks, ∃ b, ∀ i ∈ a, c i = b

/-- Each block is a distinct label, even when its positions are scattered. -/
theorem block_coloring {l : List (List ℕ)} {d : ℕ}
    (order : l.flatten.Perm (List.range (d+1))) (ne : ∀ a ∈ l, a ≠ []) :
    ∃ c, Respects c l ∧ l.length ≤ (boundary c d).card + 1 := by
  have nd := order.nodup_iff.mpr List.nodup_range
  have dis := List.nodup_flatten.mp nd
  have unique : ∀ a ∈ l, ∀ b ∈ l, ∀ i ∈ a, i ∈ b → a = b := by
    intro a ha b hb i hi hj
    by_contra neq
    have t : List.Disjoint a b := dis.2.forall ha hb neq
    exact t hi hj
  have has (i : ℕ) : ∃ a : List ℕ, ∀ b ∈ l, i ∈ b → a = b := by
    by_cases h : ∃ b ∈ l, i ∈ b
    · obtain ⟨b,hb,m⟩ := h
      exact ⟨b,fun u hu v => unique _ hb _ hu i m v⟩
    · exact ⟨[],fun b hb m => (h ⟨b,hb,m⟩).elim⟩
  choose p hp using has
  have sub : l.toFinset ⊆ (range (d+1)).image p := by
    intro a ha
    have mem := List.mem_toFinset.mp ha
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (ne _ mem)
    have m := order.mem_iff.mp (List.mem_flatten.mpr ⟨a,mem,hi⟩)
    exact mem_image.mpr ⟨i,mem_range.mpr (List.mem_range.mp m),hp i a mem hi⟩
  have nodup : l.Nodup := by
    apply List.Pairwise.imp_of_mem _ dis.2
    intro a b ha _ h eq
    subst b
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (ne _ ha)
    exact h hi hi
  obtain ⟨c,hc⟩ := color p d
  have bound := (card_le_card sub).trans hc
  rw [List.toFinset_card_of_nodup nodup] at bound
  exact ⟨c ∘ p,fun a ha => ⟨c a,fun i hi => congrArg c (hp i a ha hi)⟩,bound⟩

variable {σ X Y K : Type} [Field K] {c : ℕ → Bool} {e : X → Y → ℕ → σ}
  {l : List (List ℕ)} {f : (ℕ → σ) → K}

theorem local_factor (he : Local c e) (x₀ : X) (y₀ : Y) {a : List ℕ}
    (hf : Uses a f) (one : ∃ b, ∀ i ∈ a, c i = b) :
    Separated (fun x y => f (e x y)) 1 := by
  obtain ⟨b,h⟩ := one
  cases b with
  | false =>
    refine ⟨Unit,inferInstance,fun _ x => f (e x y₀),fun _ _ => 1,by simp,?_⟩
    intro x y
    simpa using hf (e x y) (e x y₀) (fun i hi => (he i).1 (h i hi) _ _ _)
  | true =>
    refine ⟨Unit,inferInstance,fun _ _ => 1,fun _ y => f (e x₀ y),by simp,?_⟩
    intro x y
    simpa using hf (e x y) (e x₀ y) (fun i hi => (he i).2 (h i hi) _ _ _)

theorem product (he : Local c e) (x₀ : X) (y₀ : Y) (hf : Factored l f)
    (ok : Respects c l) : Separated (fun x y => f (e x y)) 1 := by
  induction hf with
  | singleton h => exact local_factor he x₀ y₀ h (ok _ List.mem_cons_self)
  | cons h _ ih =>
    exact (local_factor he x₀ y₀ h (ok _ List.mem_cons_self)).mul
      (ih fun a ha => ok a (List.mem_cons_of_mem _ ha))

variable {Q : Type} [Fintype Q] {d : ℕ} {a b : Q} {J : Type} [Fintype J]
  {terms : J → (ℕ → Var ℕ Q) → K}

/-- Distinct partitions are allowed. The hypothesis is a common cut,
not a common ordering, a common partition, or positivity of the terms. -/
theorem shared (blocks : J → List (List ℕ)) (locality : ∀ j, Factored (blocks j) (terms j))
    (ok : ∀ j, Respects c (blocks j))
    (eq : ∀ z, target K (List.range (d+1)) a b z = ∑ j, terms j (pick z)) :
    Fintype.card Q ^ (boundary c d).card ≤ Fintype.card J := by
  let E := fun x y : CutWord Q c d => pick (probe a b x y)
  have hp : Local c E := by
    intro i
    have hi := probe_local a b c d i
    exact ⟨fun h x y z => congrArg (i, ·) (hi.1 h x y z),
      fun h x y z => congrArg (i, ·) (hi.2 h x y z)⟩
  have le := (Separated.sum (F := fun j x y => terms j (E x y))
    fun j => product hp (fun _ => a) (fun _ => a) (locality j) (ok j)).rank_le
  have id : Matrix.of (fun x y => ∑ j, terms j (E x y)) =
      (1 : Matrix (CutWord Q c d) (CutWord Q c d) K) := by
    ext x y
    rw [Matrix.of_apply, Matrix.one_apply]
    exact (eq (probe a b x y)).symm.trans (probe_identity K a b x y)
  rw [id,Matrix.rank_one,mul_one] at le
  simpa [CutWord,Fintype.card_fun] using le

theorem fixed (order : l.flatten.Perm (List.range (d+1))) (ne : ∀ u ∈ l, u ≠ [])
    (locality : ∀ j, Factored l (terms j))
    (eq : ∀ z, target K (List.range (d+1)) a b z = ∑ j, terms j (pick z)) :
    Fintype.card Q ^ (l.length - 1) ≤ Fintype.card J := by
  obtain ⟨c,hc,large⟩ := block_coloring order ne
  let _ : Nonempty Q := ⟨a⟩
  exact (Nat.pow_le_pow_right Fintype.card_pos (show l.length - 1 ≤ (boundary c d).card by omega)).trans
    (shared (fun _ => l) locality (fun _ => hc) eq)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.BlockCut
