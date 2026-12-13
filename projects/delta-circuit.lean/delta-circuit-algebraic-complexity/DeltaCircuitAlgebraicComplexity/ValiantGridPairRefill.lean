import DeltaCircuitAlgebraicComplexity.ValiantGridSubsumMinimal

/-! Combine two terms by buying precisely the missing multiplicities.
An essential partial sum makes the directed refill cost large both ways. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K A : Type} [Field K] [Fintype A] {q B : ℝ}
  {f : Fin k → Tensor (Arena d) A K} {i j : Fin k} {l r : List (Kind d K)}

def jointList (l r : List (Kind d K)) :=
  batch (fun a => max (l.count a) (r.count a))

def refill (l r : List (Kind d K)) :=
  ∑ a : Kind d K, max (spent r a - spent l a) 0

theorem joint_mass (l r : List (Kind d K)) : mass (jointList l r) = mass l + refill l r := by
  rw [mass_eq,mass_eq,refill,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [jointList,count_batch,Nat.cast_max]
  unfold spent
  rcases le_total ((l.count a):ℝ) (r.count a) with le | le
  · rw [max_eq_right le,max_eq_left (sub_nonneg.mpr (mul_le_mul_of_nonneg_right le a.nonneg))]
    ring
  · rw [max_eq_left le,max_eq_right (sub_nonpos.mpr (mul_le_mul_of_nonneg_right le a.nonneg)),
      add_zero]

theorem merge_pair (bit : Single 1 (allBit d K) q)
    (left : Locally (assemble l) (box (f i))) (right : Locally (assemble r) (box (f j))) :
    Single 1 (box (f i + f j)) (q * Real.exp (mass l + refill l r)) := by
  have a : Locally (assemble (jointList l r)) (assemble l) :=
    cover_list (fun x => by rw [jointList,count_batch]; exact le_max_left _ _)
  have b : Locally (assemble (jointList l r)) (assemble r) :=
    cover_list (fun x => by rw [jointList,count_batch]; exact le_max_right _ _)
  rw [← joint_mass]
  exact (bit.stock (buy_list (jointList l r))).image ((a.comp left).select (b.comp right))

theorem Essential.refill_lower (h : Essential (Real.exp B) f) (ne : i ≠ j)
    (bit : Single 1 (allBit d K) q)
    (left : Locally (assemble l) (box (f i))) (right : Locally (assemble r) (box (f j))) :
    B < Real.log q + mass l + refill l r := by
  have lt := h.pair_lower ne (merge_pair bit left right)
  rw [← Real.exp_log bit.pos,← Real.exp_add,Real.exp_lt_exp] at lt
  rw [add_assoc]
  exact lt

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
