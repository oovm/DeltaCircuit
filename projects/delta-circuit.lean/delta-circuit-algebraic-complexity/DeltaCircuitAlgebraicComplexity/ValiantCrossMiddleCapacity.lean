import DeltaCircuitAlgebraicComplexity.ValiantCrossFixedOrder

/-! Encode a rectangular array with a free middle index using two ordered observations. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S Z J : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [DecidableEq I] [Fintype Z] [Fintype J]

namespace Residue

variable {B : Type} [Fintype B]

theorem recover_middle (X : Residue K I Q R S) (w : (J × B × J) → K)
    (a c : J ↪ I) (b : B ↪ I) (p : Fin 3 ↪ J)
    (ab : ∀ x y, b y ≠ a x) (ac : ∀ x z, c z ≠ a x) (bc : ∀ y z, c z ≠ b y)
    (v : X.quiet w (fun z => a z.1) (fun z => b z.2.1) (fun z => c z.2.2))
    (small : 160 * (Fintype.card J * X.slack) + 27 * X.slack < Fintype.card Q) :
    ∀ z, w z = 0 := by
  classical
  rintro ⟨x,y,z⟩
  let i : J × B × J → J := Prod.fst
  let j : J × B × J → I := fun d => b d.2.1
  let k : J × B × J → J := fun d => d.2.2
  let r := keep w (a ∘ i) (a x)
  let s := keep r (c ∘ k) (c z)
  have h := X.only_order w a c j i k (a x) (fun d => ab x d.2.1) (fun d => ac x (k d)) v
  have read : ∑ d, s d • hit K Q (j d) (b y) = w (x,y,z) • (1 : EndMat Q K) := by
    rw [Finset.sum_eq_single (x,y,z)]
    · simp [s,r,keep,hit,i,j,k]
    · rintro ⟨x',y',z'⟩ _ ne
      by_cases hx : x' = x
      · by_cases hy : y' = y
        · have hz : z' ≠ z := fun f => ne (by rw [hx,hy,f])
          simp [s,keep,k,c.injective.ne hz]
        · simp [hit,j,b.injective.ne hy]
      · simp [s,r,keep,i,a.injective.ne hx]
    · simp
  by_contra nz
  refine (not_le_of_gt small) (X.fixed_order r j c k (c z) (b y)
    (fun d => (bc d.2.1 z).symm) (p.trans a)
    (fun t d => ab (p t) d.2.1) (fun t d => ac (p t) d) h ?_)
  change Fintype.card Q ≤ (∑ d, s d • hit K Q (j d) (b y)).rank
  rw [read,rank_smul_of_mem_nonZeroDivisors _ (isUnit_iff_ne_zero.mpr nz).mem_nonZeroDivisors,
    rank_one]

/-- Two matrices of the same order suffice. The size of the middle
alphabet appears only on the demand side of the dimension inequality. -/
theorem middle_capacity (X : Residue K I Q R S) (a c : J ↪ I) (b : B ↪ I)
    (p : Fin 3 ↪ J) (ab : ∀ x y, b y ≠ a x) (ac : ∀ x z, c z ≠ a x)
    (bc : ∀ y z, c z ≠ b y)
    (small : 160 * (Fintype.card J * X.slack) + 27 * X.slack < Fintype.card Q) :
    Fintype.card J * (Fintype.card B * Fintype.card J) ≤ 2 * Fintype.card Q ^ 2 := by
  classical
  let code (z : J × B × J) : Fin 2 → EndMat Q K :=
    ![word X.L (a z.1) (b z.2.1) (c z.2.2),word X.N (a z.1) (b z.2.1) (c z.2.2)]
  have ind : LinearIndependent K code := by
    rw [Fintype.linearIndependent_iff]
    intro w h
    have rows (i : Fin 2) : ∑ z, w z • code z i = 0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using congrFun h i
    exact X.recover_middle w a c b p ab ac bc ⟨rows 0,rows 1⟩ small
  have lim := ind.fintype_card_le_finrank
  simpa only [Fintype.card_prod,Module.finrank_pi_fintype,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,EndMat,Module.finrank_matrix,
    Module.finrank_self,mul_one,pow_succ,pow_zero,one_mul,mul_assoc] using lim

end Residue

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
