import DeltaCircuitAlgebraicComplexity.ValiantWireFacingBarrier

/-! Aligned and mixed terms are separated only after fixing an actual
repair. The charge for the mixed part is its rank after cancellation.
No minimality or restriction on the mixed cut layouts is needed. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}

variable {s : E → Bool}

def subtotalAt (o : Input E w) (a : I → Ends E Bool) (u v : I → Table E K w)
    (side : I → Bool) (f : I → Table E K w) (R : Finset I) :=
  ∑ i ∈ R, replace (a i) o (u i) (v i) (side i) (f i)

omit [Fintype E] in
theorem subtotal_mem (f : I → Table E K w) (R : Finset I) :
    subtotalAt o a u v side f R ∈ outside (univ \ R) o a u v side := by
  refine ⟨f,?_⟩
  change subtotalAt o a u v side f (univ \ (univ \ R)) = _
  have eq : (univ : Finset I) \ (univ \ R) = R := by ext i; simp
  rw [eq]

theorem rank_plus (s : E → Bool) (A B : Table E K w) :
    cutRank (face s) (A + B) ≤ cutRank (face s) A + cutRank (face s) B := by
  rw [cut_rank,cut_rank,cut_rank]
  have eq : read s (A+B) = read s A + read s B := rfl
  rw [eq]
  let A' := read s A
  let B' := read s B
  let F : Bool → Word E w → Word E w → K := fun b => if b then A' else B'
  let r : Bool → ℕ := fun b => if b then A'.rank else B'.rank
  have term (b : Bool) (_ : b ∈ (univ : Finset Bool)) : Separated (F b) (r b) := by
    cases b
    · exact factor_rank B'
    · exact factor_rank A'
  have bd := (Chain.Live.separated_batch (F := F) (r := r) univ term).rank_le
  have mat : Matrix.of (fun x y => ∑ b, F b x y) = A' + B' := by
    ext x y
    simp [F,Fintype.sum_bool,add_comm]
  rw [mat] at bd
  simpa [r,Fintype.sum_bool,add_comm] using bd

theorem mixed_charge (f : I → Table E K w) (L R : Finset I) (sub : L ⊆ R)
    (J : Finset E) (s : E → Bool) (rev : I → Bool) :
    w ^ J.card ≤ (∑ i ∈ L, w ^ leaks J (orient s (a i)) (rev i)) +
      (cutRank (face s) (agree K - subtotalAt o a u v side f R) +
        cutRank (face s) (subtotalAt o a u v side f (R \ L))) := by
  let H := subtotalAt o a u v side f
  have proj := residual_projection (subtotal_mem (o := o) (a := a) (u := u)
    (v := v) (side := side) f L) J s rev
  have eq : (univ : Finset I) \ (univ \ L) = L := by ext i; simp
  rw [eq] at proj
  have split : H (R \ L) + H L = H R := sum_sdiff sub
  have balance : agree K - H L = (agree K - H R) + H (R \ L) := by
    rw [← split]
    abel
  refine proj.trans (Nat.add_le_add_left ?_ _)
  change cutRank (face s) (agree K - H L) ≤ _
  rw [balance]
  exact rank_plus _ _ _

theorem projected_mass (f : I → Table E K w) (L R : Finset I) (sub : L ⊆ R)
    (s : E → Bool) (rev : I → Bool) (pos : 0 < w) {p : ℕ}
    (save : ∀ i ∈ L, (p : ℤ) ≤ ∑ e, signAt (orient s (a i)) (rev i) e) :
    w ^ Fintype.card E ≤ L.card * w ^ (Fintype.card E - p) +
      (cutRank (face s) (agree K - subtotalAt o a u v side f R) +
        cutRank (face s) (subtotalAt o a u v side f (R \ L))) := by
  have proj := mixed_charge (o := o) (u := u) (v := v) (a := a) (side := side) f L R sub univ s rev
  rw [card_univ] at proj
  refine proj.trans (Nat.add_le_add_right ?_ _)
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  apply Nat.pow_le_pow_right pos
  have count := sign_sum univ (orient s (a i)) (rev i)
  rw [card_univ] at count
  have good := save i hi
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
