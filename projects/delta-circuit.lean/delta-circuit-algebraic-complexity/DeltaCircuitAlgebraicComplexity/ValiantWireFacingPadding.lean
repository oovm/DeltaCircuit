import Mathlib.FieldTheory.Finite.GaloisField
import DeltaCircuitAlgebraicComplexity.ValiantWireFacingSyndrome

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}


variable [CharP K 2] {r n : ℕ}

theorem checksum_table (hn : n ≠ 0) (alphabet : w ≤ 2^n)
    (points : Fintype.card E ≤ 2^n) (r : ℕ) :
    ∃ F : Table E K w, Passes r F ∧ (∀ s z, F (orient s z) = F z) ∧
      ∀ s, (read s F).rank ≤ (2^n)^r := by
  let L := GaloisField 2 n
  let : Fintype L := Fintype.ofFinite _
  have card : Fintype.card L = 2^n := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 n hn
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card E ≤ Fintype.card L by rwa [card])
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin w) ≤ Fintype.card L by rwa [Fintype.card_fin,card])
  refine ⟨compareLabels K (moments r a b),
    passes_of_near (CharTwo.add_self_eq_zero 1) (moments_flip a b _)
      (moments_near a.injective b.injective),moments_flip a b r,fun s => ?_⟩
  rw [symmetric_read (moments_flip a b _) s]
  simpa only [Fintype.card_fun,Fintype.card_fin,card] using
    (labels_rank (K := K) (moments r a b))

/-- For every sufficiently large alphabet, even all the tests together
admit a single fully crossed cut below the next exponent. -/
theorem cheap_false_table (gap : r < Fintype.card E) (points : Fintype.card E ≤ w)
    (large : 2^r < w) :
    ∃ F : Table E K w, F ≠ agree K ∧ Passes r F ∧
      ∀ s, cutRank (face s) F < w^(r+1) := by
  have big : 1 < w := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide : 0 < 2)) large
  let n := (Nat.log 2 w).succ
  have hw : w ≤ 2^n := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) w).le
  have sizes : (2^n)^r < w^(r+1) := by
    have cap : 2^n ≤ w*2 := by
      rw [show n = Nat.log 2 w + 1 from rfl,pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (by omega))
    refine lt_of_le_of_lt (Nat.pow_le_pow_left cap _) ?_
    rw [mul_pow,pow_succ]
    exact Nat.mul_lt_mul_of_pos_left large (by positivity)
  obtain ⟨F,pass,_,upper⟩ := checksum_table (K := K) (Nat.succ_ne_zero _) hw
    (points.trans hw) r
  have ub (s : E → Bool) : cutRank (face s) F < w^(r+1) := by
    rw [cut_rank]
    exact (upper s).trans_lt sizes
  refine ⟨F,?_,pass,ub⟩
  intro eq
  have bad := ub (fun _ => false)
  rw [eq,exact_target] at bad
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by omega : 0 < w) gap)) bad

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
