import DeltaCircuitAlgebraicComplexity.ValiantCrossPeel

/-! A common zero of eight matrix observations forces every coefficient to vanish under the slack bound. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S Z J : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [DecidableEq I] [Fintype Z] [Fintype J]

namespace Residue

theorem last_test (X : Residue K I Q R S) (w : Z → K) (c : J → I) (k : Z → J) (t : I)
    (p : (∑ z, w z • X.L (c (k z))).rank ≤ 8 * (Fintype.card J * X.slack))
    (q : (∑ z, w z • X.N (c (k z))).rank ≤ 8 * (Fintype.card J * X.slack)) :
    (∑ z, w z • hit K Q (c (k z)) t).rank ≤ 17 * (Fintype.card J * X.slack) := by
  refine (read_cap w (fun z => X.L (c (k z))) (fun z => X.N (c (k z))) _
    (fun z => X.err (c (k z)) t) (X.Y t) (fun z => X.atom _ t)).trans ?_
  exact (Nat.add_le_add (Nat.add_le_add p q) (X.single w c k t)).trans (by omega)

/-- Four orders and two actions per order recover each coefficient.
The three address sets need not be intervals. -/
theorem recover (X : Residue K I Q R S) (w : (J × J × J) → K)
    (a b c : J ↪ I) (ab : ∀ x y, b y ≠ a x) (ac : ∀ x z, c z ≠ a x)
    (bc : ∀ y z, c z ≠ b y)
    (u : X.quiet w (fun z => b z.2.1) (fun z => c z.2.2) (fun z => a z.1))
    (v : X.quiet w (fun z => a z.1) (fun z => b z.2.1) (fun z => c z.2.2))
    (p : X.quiet w (fun z => c z.2.2) (fun z => b z.2.1) (fun z => a z.1))
    (q : X.quiet w (fun z => a z.1) (fun z => c z.2.2) (fun z => b z.2.1))
    (small : 17 * (Fintype.card J * X.slack) < Fintype.card Q) : ∀ z, w z = 0 := by
  classical
  rintro ⟨x,y,z⟩
  let i : J × J × J → J := Prod.fst
  let j : J × J × J → J := fun d => d.2.1
  let k : J × J × J → J := fun d => d.2.2
  let r := keep w (a ∘ i) (a x)
  let s := keep r (b ∘ j) (b y)
  have h := X.peel w a b c i j k (a x) (fun d => ab x (j d)) (fun d => ac x (k d)) u v
  have g := X.peel w a c b i k j (a x) (fun d => ac x (k d)) (fun d => ab x (j d)) p q
  have e := X.peel_again r b c j k (b y) (fun d => bc y (k d)) g.1 g.2 h.1 h.2
  have m := X.last_test s c k (c z) e.1 e.2
  have read : ∑ d, s d • hit K Q (c (k d)) (c z) = w (x,y,z) • (1 : EndMat Q K) := by
    rw [Finset.sum_eq_single (x,y,z)]
    · simp [s,r,keep,hit,i,j,k]
    · rintro ⟨x',y',z'⟩ _ ne
      by_cases hx : x' = x
      · by_cases hy : y' = y
        · have hz : z' ≠ z := fun f => ne (by rw [hx,hy,f])
          simp [hit,k,c.injective.ne hz]
        · simp [s,keep,j,b.injective.ne hy]
      · simp [s,r,keep,i,a.injective.ne hx]
    · simp
  by_contra nz
  rw [read,rank_smul_of_mem_nonZeroDivisors _ (isUnit_iff_ne_zero.mpr nz).mem_nonZeroDivisors,
    rank_one] at m
  exact (not_le_of_gt small) m

end Residue

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
