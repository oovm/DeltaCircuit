import DeltaCircuitAlgebraicComplexity.ValiantSweepCrossing

/-! Erase the same exceptional port assignments in all batches. A single
point costs at most one separated product across any chosen region. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K : Type} [Field K] {d r : ℕ}

theorem join_eq (c : Side) (x y z : Ports Q d) :
    join c x y = z ↔ join c x z = z ∧ join c z y = z := by
  have a (u v t : Ports Q d) : join c (join c u v) t = join c u t := by
    apply Prod.ext <;> funext i
    · cases h : c i.val <;> simp [join,h]
    · cases h : c (i.val+1) <;> simp [join,h]
  have b (u v t : Ports Q d) : join c u (join c v t) = join c u t := by
    apply Prod.ext <;> funext i
    · cases h : c i.val <;> simp [join,h]
    · cases h : c (i.val+1) <;> simp [join,h]
  constructor
  · rintro rfl
    exact ⟨b _ _ _,a _ _ _⟩
  · rintro ⟨l,h⟩
    exact (a x z y).symm.trans (by rw [l,h])

def mask (E : Finset (Ports Q d)) (f : Ports Q d → K) (z : Ports Q d) :=
  if z ∈ E then 0 else f z

theorem mask_cost {c : Side} {f : Ports Q d → K}
    (h : Separated (fun x y => f (join c x y)) r) (E : Finset (Ports Q d)) :
    Separated (fun x y => mask E f (join c x y)) (r + E.card) := by
  induction E using Finset.induction_on with
  | empty => simpa [mask] using h
  | @insert z E hz ih =>
    let u := fun x => if join c x z = z then -f z else 0
    let v := fun y => if join c z y = z then (1 : K) else 0
    have eq : (fun x y => mask (insert z E) f (join c x y)) =
        fun x y => mask E f (join c x y) + u x * v y := by
      funext x y
      by_cases same : join c x y = z
      · obtain ⟨left,right⟩ := (join_eq c x y z).mp same
        simp [mask,same,hz,u,v,left,right]
      · have notBoth := mt (join_eq c x y z).mpr same
        by_cases left : join c x z = z
        · have right : join c z y ≠ z := fun e => notBoth ⟨left,e⟩
          simp [mask,same,v,right]
        · simp [mask,same,u,left]
    rw [eq,card_insert_of_notMem hz,← Nat.add_assoc]
    exact ih.add (Separated.single u v)

variable {J : Type} [Fintype Q] {m : ℕ} {rj : J → ℕ}

def Off (z : Ports Q d) := z.1 ≠ z.2

/-- No equality assumption is needed on the diagonal. An isolated batch
can retain at most this many nonzero diagonal entries. -/
theorem isolated (S : Finset J) (g : J → Ports Q d → K) (c : J → Side)
    (root : ∀ i, c i 0 = true)
    (compatible : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ Cross d (c i) (c j))
    (cost : ∀ j, Separated (fun x y => g j (join (c j) x y)) (rj j))
    (large : ∀ j, m ≤ (boundary (c j) d).card)
    (base : Q) (zero : ∀ z, Off z → ∑ j ∈ S, g j z = 0) :
    (live line (fun z => ∑ j ∈ S, g j z)).card ≤
      (∑ j ∈ S, rj j) * Fintype.card Q ^ (d-m) := by
  obtain ⟨w,hw⟩ := weights Q d
  let P := fun i => region Q w (c i)
  let level := fun i => (slots d (c i)).card
  have ord (i) (hi : i ∈ S) (j) (hj : j ∈ S) (ne : i ≠ j) (le : level i ≤ level j) :
      Inside (P i) (P j) ∨ Apart (P i) (P j) := by
    by_cases sub : Within d (c i) (c j)
    · exact Or.inl (nested Q w sub)
    right
    apply disjoint Q w
    intro a ha ea
    by_contra bad
    exact compatible i hi j hj ne (four (root _) (root _) le sub (fun sep => bad (sep a ha ea)))
  have neg (z : Ports Q d) (hz : net w z < 0) : ∑ j ∈ S, g j z = 0 := by
    apply zero
    intro e
    simp [net,e] at hz
  let _ : Nonempty Q := ⟨base⟩
  have bound (i) (_ : i ∈ S) (t : ℤ) :
      (univ.filter fun x : PathWord Q d => (P i).score (line x) = t).card ≤
        Fintype.card Q ^ (d-m) :=
    (thin hw (c i) t).trans (Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le_sub_left (large i) d))
  rw [sum_mul]
  exact cover (P := P) (r := rj) (n := fun _ => Fintype.card Q ^ (d-m))
    S (line (fun _ => base)) level ord (net_line w) bound g (fun i _ => cost i) neg

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
