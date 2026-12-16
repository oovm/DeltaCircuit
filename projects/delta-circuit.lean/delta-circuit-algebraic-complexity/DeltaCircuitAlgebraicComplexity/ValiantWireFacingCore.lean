import DeltaCircuitAlgebraicComplexity.ValiantWireFacingChart

/-! Face each original term in the orientation of its own first
endpoints. Together the resulting matrix blocks use a single chart. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}

open Module

theorem own_score (c : Ends E Bool) :
    (∑ e, signAt (orient c.1 c) false e) = (crossings c : ℤ) := by
  unfold crossings
  rw [← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  cases l : c.1 e <;> cases r : c.2 e <;> simp [signAt,orient,l,r]

theorem own_rank (pos : 0 < w) (c : Ends E Bool) (U V : Table E K w) :
    (read c.1 (piece c o U V)).rank ≤ w^(Fintype.card E - crossings c) := by
  have count := sign_sum univ (orient c.1 c) false
  rw [own_score,card_univ] at count
  refine (oriented_term c.1 c false U V (o := o)).trans ?_
  exact Nat.pow_le_pow_right pos (by omega)

def Supports (W : Submodule K (Word E w → K)) (o : Input E w) (a : I → Ends E Bool)
    (u v : I → Table E K w) : Prop :=
  ∀ i, ∀ x ∈ W, let M := raw (a i).1 o a u v i
    M *ᵥ x = 0 ∧ x ᵥ* M = 0

theorem own_support (pos : 0 < w) (wide : ∀ i, m ≤ crossings (a i))
    (o : Input E w) (u v : I → Table E K w) :
    ∃ W : Submodule K (Word E w → K), Supports W o a u v ∧
      w^Fintype.card E ≤ finrank K W + 2 * Fintype.card I * w^(Fintype.card E-m) := by
  let M := fun i => raw (a i).1 o a u v i
  let A := fun t : Bool × I => if t.1 then (M t.2)ᵀ else M t.2
  obtain ⟨W,dim,zero⟩ := shared_kernel A univ
  refine ⟨W,?_,?_⟩
  · intro i x hx
    have both := zero (true,i) (mem_univ _) x hx
    change (M i)ᵀ *ᵥ x = 0 at both
    rw [Matrix.mulVec_transpose] at both
    exact ⟨zero (false,i) (mem_univ _) x hx,both⟩
  · have bill (t : Bool × I) : (A t).rank ≤ w^(Fintype.card E-m) := by
      have le : (M t.2).rank ≤ w^(Fintype.card E-m) :=
        (own_rank (o := o) pos (a t.2) (u t.2) (v t.2)).trans
          (Nat.pow_le_pow_right pos (Nat.sub_le_sub_left (wide t.2) _))
      unfold A
      split
      · rwa [Matrix.rank_transpose]
      · exact le
    have le := sum_le_sum (s := univ) (fun t _ => bill t)
    have ans := dim.trans (Nat.add_le_add_left le _)
    simpa only [Word, Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,
      sum_const,card_univ,smul_eq_mul] using ans

variable {T : Type} [Fintype T] {j : T → Word E w} {d : Word E w → T → K}
  {W : Submodule K (Word E w → K)}

def core (j : T → Word E w) (o : Input E w) (a : I → Ends E Bool)
    (u v : I → Table E K w) (i : I) : Matrix T T K :=
  (raw (a i).1 o a u v i).submatrix j j

def liftCore (d : Word E w → T → K) (s : E → Bool) (C : Matrix T T K)
    (z : Input E w) : K :=
  ∑ t, d (rowWord s z) t * ∑ r, d (colWord s z) r * C t r

theorem Supports.restore (h : Supports W o a u v) (chart : Charts W j d) (i : I) :
    piece (a i) o (u i) (v i) = liftCore d (a i).1 (core j o a u v i) := by
  funext z
  have eq := chart.reconstruct _ (h i) (rowWord (a i).1 z) (colWord (a i).1 z)
  change write (a i).1 (read (a i).1 (piece (a i) o (u i) (v i))) z = _ at eq
  rw [write_read] at eq
  exact eq

theorem core_rank (pos : 0 < w) (i : I) :
    (core j o a u v i).rank ≤ w^(Fintype.card E - crossings (a i)) :=
  (Matrix.rank_submatrix_le _ _ _).trans (own_rank pos _ _ _)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
