import DeltaCircuitAlgebraicComplexity.ValiantSweepPorts

/-! The cost of a laminar family of cuts is additive after normalizing
each cut by its boundary alphabet. No loss depends on the number of cuts. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live Mixed Profile
open scoped Classical

variable {Q K J : Type} [Field K] {d m : ℕ} {a b : Q}

def input (a b : Q) (z : Ports Q d) : Input Q :=
  fun i => (extend a z.1 i, if i = 0 then b else extend a z.2 (i-1))

theorem read_local (a b : Q) (d : ℕ) (c : Side) :
    Local c (fun x y : Ports Q d => pick (input a b (join c x y))) := by
  intro i
  cases i with
  | zero => constructor <;> intro h x y z <;> simp [pick,input,extend,join,h]
  | succ i => constructor <;> intro h x y z <;> simp [pick,input,extend,join,h]

theorem diagonal_input (K : Type) [Field K] (a b : Q) (z : Ports Q d) :
    target K (List.range (d+1)) a b (input a b z) = if z.1 = z.2 then 1 else 0 := by
  have iff : wires (input a b z) (List.range (d+1)) a b ↔ z.1 = z.2 := by
    rw [wires_range]
    constructor
    · rintro ⟨_,_,ok⟩
      funext i
      simpa [input,extend,i.isLt] using (ok i.val i.isLt).symm
    · intro same
      simp [input,extend,same]
  simp [target,iff]

def Ordered (d : ℕ) (c : J → Side) (level : J → ℕ) : Prop :=
  ∀ i j, i ≠ j → level i ≤ level j → Within d (c i) (c j) ∨ Separate d (c i) (c j)

variable [Fintype Q] [Fintype J] {c : J → Side} {level : J → ℕ}

/-- A budget for the actual sum assigned to each side suffices. -/
theorem weighted (g : J → Ports Q d → K) (r : J → ℕ) (ord : Ordered d c level)
    (low : ∀ j, Separated (fun x y => g j (join (c j) x y)) (r j))
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z) :
    Fintype.card Q ^ d ≤ ∑ j, r j * Fintype.card Q ^ (d-(boundary (c j) d).card) := by
  obtain ⟨w,hw⟩ := weights Q d
  have neg (z : Ports Q d) (hz : net w z < 0) : ∑ j, g j z = 0 := by
    rw [← eq,diagonal_input]
    apply ite_eq_right
    intro same
    simp [net,same] at hz
  let P := fun i => region Q w (c i)
  have ok (i : J) (_ : i ∈ univ) (j : J) (_ : j ∈ univ) (ne : i ≠ j) (le : level i ≤ level j) :
      Inside (P i) (P j) ∨ Apart (P i) (P j) :=
    (ord i j ne le).imp (nested Q w) (disjoint Q w)
  have bound := cover (P := P) (r := r)
    (n := fun i => Fintype.card Q ^ (d-(boundary (c i) d).card))
    univ (line (fun _ => a)) level ok (net_line w)
    (fun i _ => thin hw (c i)) g (fun i _ => low i) neg
  have all : live line (fun z => ∑ i, g i z) = univ := by
    ext x
    simp [live,← eq,diagonal_input,line]
  rw [all,card_univ] at bound
  simpa only [PathWord,Fintype.card_fun,Fintype.card_fin] using bound

theorem products {u : J → (ℕ → Var ℕ Q) → K} (blocks : J → List (List ℕ))
    (ord : Ordered d c level) (large : ∀ i, m ≤ (boundary (c i) d).card)
    (locality : ∀ i, Factored (blocks i) (u i))
    (ok : ∀ i, BlockCut.Respects (c i) (blocks i))
    (eq : ∀ z, target K (List.range (d+1)) a b z = ∑ j, u j (pick z)) :
    Fintype.card Q ^ m ≤ Fintype.card J := by
  let g := fun i (z : Ports Q d) => u i (pick (input a b z))
  let base : Ports Q d := line (fun _ => a)
  have bound := weighted (a := a) (b := b) g (fun _ => 1) ord
    (fun i => BlockCut.product (read_local a b d (c i)) base base (locality i) (ok i))
    (fun z => eq _)
  let _ : Nonempty Q := ⟨a⟩
  have pos := Fintype.card_pos (α := Q)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos d)
  calc
    _ ≤ Fintype.card Q ^ m * ∑ j, 1 * Fintype.card Q ^ (d-(boundary (c j) d).card) :=
      Nat.mul_le_mul_left _ bound
    _ ≤ ∑ _j : J, Fintype.card Q ^ d := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      have size : (boundary (c i) d).card ≤ d :=
        (card_filter_le _ _).trans (card_range d).le
      have ge := large i
      rw [one_mul,← pow_add]
      exact Nat.pow_le_pow_right pos (by omega)
    _ = _ := by simp

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
