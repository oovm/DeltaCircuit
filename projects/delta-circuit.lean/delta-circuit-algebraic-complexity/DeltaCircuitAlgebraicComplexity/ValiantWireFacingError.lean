import DeltaCircuitAlgebraicComplexity.ValiantWireFacingBand

/-! A coefficient constraint stronger than a lower bound on rank:
the band subtotal agrees with the identity on a large subspace. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}

variable {p : ℕ}

theorem oriented_term (s : E → Bool) (c : Ends E Bool) (rev : Bool)
    (U V : Table E K w) :
    (read s (piece c o U V)).rank ≤ w ^ leaks univ (orient s c) rev := by
  let d := orient s c
  let b := orient s o
  let L := U ∘ orient s
  let R := V ∘ orient s
  let A := Matrix.of fun x y => piece d b L R (query univ b.1 x y)
  have bound : A.rank ≤ w ^ leaks univ d rev :=
    ((query_charge univ b d rev).separated L R).rank_le
  let j : Word E w → (↥(univ : Finset E) → Fin w) := fun x e => x e
  have eq : read s (piece c o U V) = A.submatrix j j := by
    ext x y
    have wire : orient s (query univ b.1 (j x) (j y)) = assemble s x y := by
      apply Prod.ext <;> funext e <;> cases he : s e <;>
        simp [orient,query,fill,j,assemble,splice,face,dup,he]
    simp only [read,Matrix.of_apply,A,Matrix.submatrix_apply,piece,L,R,d,b,
      Function.comp_apply,orient_splice,orient_twice,wire]
  rw [eq]
  exact (Matrix.rank_submatrix_le _ _ _).trans bound

theorem skew_rank (pos : 0 < w) (s : E → Bool) (S : Finset I)
    (out : ∀ i ∈ S, skew s p (a i)) :
    (read s (portion S o a u v)).rank ≤ S.card * w ^ (Fintype.card E - p) := by
  let F := fun i => read s (piece (a i) o (u i) (v i))
  have sub (i) (hi : i ∈ S) : (F i).rank ≤ w ^ (Fintype.card E - p) := by
    obtain ⟨rev,good⟩ := out i hi
    refine (oriented_term s (a i) rev (u i) (v i) (o := o)).trans ?_
    apply Nat.pow_le_pow_right pos
    have eq := sign_sum univ (orient s (a i)) rev
    rw [card_univ] at eq
    omega
  have sum := (Chain.Live.separated_batch (F := fun i x y => F i x y)
    (r := fun i => (F i).rank) S (fun i _ => factor_rank (F i))).rank_le
  have mat : read s (portion S o a u v) = Matrix.of (fun x y => ∑ i ∈ S, F i x y) := by
    ext x y
    simp only [read,Matrix.of_apply,F,portion,Finset.sum_apply]
  rw [mat]
  refine sum.trans ?_
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum sub

theorem band_error (total : ∀ z, agree K z = ∑ i, piece (a i) o (u i) (v i) z)
    (pos : 0 < w) (s : E → Bool) (p : ℕ) :
    (1 - read s (portion (band a s p) o a u v)).rank ≤
      (univ \ band a s p : Finset I).card * w ^ (Fintype.card E - p) := by
  have eq : agree K = ∑ i, piece (a i) o (u i) (v i) := by
    funext z
    rw [Finset.sum_apply,total]
  have split : agree K - portion (band a s p) o a u v =
      portion (univ \ band a s p) o a u v := by
    rw [eq,← sum_sdiff (subset_univ (band a s p)),portion,add_sub_cancel_right]
    rfl
  have sub : 1 - read s (portion (band a s p) o a u v) =
      read s (agree K - portion (band a s p) o a u v) := by
    rw [← read_agree (K := K) (w := w) s]
    rfl
  rw [sub,split]
  apply skew_rank pos
  intro i hi
  simpa [band] using hi

theorem small_error (total : ∀ z, agree K z = ∑ i, piece (a i) o (u i) (v i) z)
    (pos : 0 < w) (room : p+1 ≤ Fintype.card E)
    (small : Fintype.card I < w^p) (s : E → Bool) :
    (1 - read s (portion (band a s (p+1)) o a u v)).rank < w^(Fintype.card E-1) := by
  have few := (card_le_univ (univ \ band a s (p+1))).trans_lt small
  have lt := Nat.mul_lt_mul_of_pos_right few (pow_pos pos (Fintype.card E - (p+1)))
  rw [← pow_add,show p + (Fintype.card E - (p+1)) = Fintype.card E - 1 by omega] at lt
  exact (band_error total pos s _).trans_lt lt

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
