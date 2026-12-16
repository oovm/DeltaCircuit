import DeltaCircuitAlgebraicComplexity.ValiantWireFacingMatrix

/-! A two-sided elimination in the original repair space. The product
retains the overlap of the two actions. A separate annihilation test
determines when no repair can achieve a smaller rank. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}

variable {s : E → Bool} {W : Submodule K (Table E K w)}
  {P Q : Square E K w}

def Free (s : E → Bool) (W : Submodule K (Table E K w)) (P Q : Square E K w) : Prop :=
  (∀ M, write s ((1 - P) * M) ∈ W) ∧ (∀ M, write s (M * (1 - Q)) ∈ W)

def Kills (s : E → Bool) (W : Submodule K (Table E K w)) (P Q : Square E K w) : Prop :=
  ∀ G ∈ W, P * read s G * Q = 0

omit [Fintype E] in
theorem write_add (s : E → Bool) (A B : Square E K w) :
    write s (A + B) = write s A + write s B := rfl

omit [Fintype E] in
theorem write_sub (s : E → Bool) (A B : Square E K w) :
    write s (A - B) = write s A - write s B := rfl

theorem target_write (s : E → Bool) : write s (1 : Square E K w) = agree K := by
  rw [← read_agree,write_read]

theorem Free.reduce (free : Free s W P Q) {G : Table E K w} (hg : G ∈ W) :
    agree K - write s (P * (1 - read s G) * Q) ∈ W := by
  let A := (1 : Square E K w) - read s G
  have alg : 1 - P * A * Q = read s G + ((1 - P) * A + P * A * (1 - Q)) := by
    rw [sub_mul (1 : Square E K w) P A,one_mul,mul_sub (P * A) 1 Q,mul_one]
    unfold A
    abel
  have sum := W.add_mem hg (W.add_mem (free.1 A) (free.2 (P * A)))
  rw [← write_add,← write_read s G,← write_add,← alg,write_sub,target_write] at sum
  exact sum

theorem Free.realize (free : Free s W P Q) {G : Table E K w} (hg : G ∈ W) :
    ∃ H ∈ W, cutRank (face s) (agree K - H) = (P * (1 - read s G) * Q).rank := by
  refine ⟨_,free.reduce hg,?_⟩
  rw [sub_sub_cancel,cut_rank,read_write]

theorem Free.product (free : Free s W P Q) :
    ∃ H ∈ W, cutRank (face s) (agree K - H) = (P * Q).rank := by
  have eq : read s (0 : Table E K w) = 0 := rfl
  simpa only [eq,sub_zero,mul_one] using free.realize W.zero_mem

theorem Kills.lower (kill : Kills s W P Q) {G : Table E K w} (hg : G ∈ W) :
    (P * Q).rank ≤ cutRank (face s) (agree K - G) := by
  rw [cut_rank]
  let A := read s (agree K - G)
  have eq : P * A * Q = P * Q := by
    have sub : A = read s (agree K : Table E K w) - read s G := rfl
    rw [sub,read_agree,mul_sub,mul_one,sub_mul,kill G hg,sub_zero]
  rw [← eq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem Free.exact (free : Free s W P Q) (kill : Kills s W P Q) (b : ℕ) :
    (∃ G ∈ W, cutRank (face s) (agree K - G) ≤ b) ↔ (P * Q).rank ≤ b := by
  constructor
  · rintro ⟨G,hg,le⟩
    exact (kill.lower hg).trans le
  · intro le
    obtain ⟨G,hg,eq⟩ := free.product
    exact ⟨G,hg,eq.le.trans le⟩

theorem residual_bound (h : Least m o a u v) (wide : m ≤ Fintype.card E)
    (free : Free s (outside S o a u v side) P Q) {G : Table E K w}
    (hg : G ∈ outside S o a u v side) :
    S.card ≤ (P * (1 - read s G) * Q).rank := by
  obtain ⟨H,mem,eq⟩ := free.realize hg
  exact (h.residual S side mem (face s) (by rwa [width])).trans_eq eq

theorem whole_bound (h : Concentrated m o a u v) (wide : m ≤ Fintype.card E)
    (whole : Linked a S) (mix : Diverse a S)
    (free : Free s (outside S o a u v side) P Q) {G : Table E K w}
    (hg : G ∈ outside S o a u v side) :
    S.card < (P * (1 - read s G) * Q).rank := by
  obtain ⟨H,mem,eq⟩ := free.realize hg
  exact (h.whole_gap (d := face s) (by rwa [width]) whole mix side mem).trans_eq eq

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
