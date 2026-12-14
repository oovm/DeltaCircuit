import DeltaCircuitAlgebraicComplexity.ValiantSweepWrong

/-! A single product covering many legal paths cannot have low cost on
the wrong inputs, even when the measuring cut is unrelated to its own. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {d m r n : ℕ}
  {c e : Side} {f : Ports Q d → K}

theorem one_diagonal (a : Q) (root : c 0 = true) (large : m ≤ (boundary c d).card)
    (low : Separated (fun x y => f (join c x y)) r)
    (zero : ∀ z, Off z → f z = 0) :
    (live line f).card ≤ r * Fintype.card Q ^ (d-m) := by
  have le := isolated (univ : Finset Unit) (fun _ => f) (fun _ => c)
    (fun _ => root) (fun i _ j _ ne => (ne (Subsingleton.elim i j)).elim)
    (rj := fun _ => r) (fun _ => low) (fun _ => large) a
    (fun z off => by simpa using zero z off)
  simpa using le

theorem readCost_mono (le : r ≤ n) : readCost r ≤ readCost n :=
  Nat.mul_le_mul (Nat.mul_le_mul le le) (Nat.add_le_add (Nat.mul_le_mul le le) le)

theorem wrong_bound (a : Q) (root : c 0 = true) (large : m ≤ (boundary c d).card)
    (wide : m ≤ (boundary e d).card)
    (exchange : ∀ x y, f (join e x y) * f (join e y x) = f x * f y)
    (low : Separated (fun x y => wrongPart f (join c x y)) r) :
    (live line f).card ≤ (readCost r + 1) * Fintype.card Q ^ (d-m) := by
  rcases (live line f).eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · simp [empty]
  let s := live line (diagRead f e (line x))
  let T := across d e
  have sub : live line f ⊆ s ∪ fixedAt x T := by
    intro y hy
    by_cases hit : y ∈ fixedAt x T
    · exact mem_union_right _ hit
    have diff : ¬ ∀ i ∈ T, x i = y i := fun h => hit (mem_filter.mpr ⟨mem_univ _,h⟩)
    push Not at diff
    obtain ⟨i,hi,ne⟩ := diff
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
      diag_keeps exchange x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 hi ne⟩)
  have tested := one_diagonal a root large (diag_cost low e (line x)) (diag_zero exchange _)
  have size : m ≤ T.card := by simpa only [T,across_card] using wide
  let _ : Nonempty Q := ⟨a⟩
  have rest := (fixed_card x T).trans
    (Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le_sub_left size d))
  rw [Nat.succ_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add tested rest))

theorem wrong_expensive (a : Q) (root : c 0 = true) (large : m ≤ (boundary c d).card)
    (wide : m ≤ (boundary e d).card)
    (exchange : ∀ x y, f (join e x y) * f (join e y x) = f x * f y)
    (many : (readCost n + 1) * Fintype.card Q ^ (d-m) < (live line f).card) :
    Expensive (wrongPart f) c n := by
  intro r low
  apply lt_of_not_ge
  intro le
  exact many.not_ge ((wrong_bound a root large wide exchange low).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (readCost_mono le) 1)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
