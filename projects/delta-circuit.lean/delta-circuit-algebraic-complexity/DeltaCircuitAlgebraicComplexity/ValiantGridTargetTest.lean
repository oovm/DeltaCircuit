import DeltaCircuitAlgebraicComplexity.ValiantGridDecoderInteraction

/-! A single normalized test detects the whole target. It kills every
paid template direction and works before choosing any decoder expansion. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open JointResponse
variable {d k r : ℕ} {K A J T : Type} [Field K] [Fintype A] [Fintype J] [Fintype T]
  {p : ℝ} {f : Fin k → Tensor (Arena d) A K} {l : Fin k → List (Kind d K)}
  {i j : Fin k} {u : List (Kind d K)}
  {W : Fin k → Submodule K (Tensor (Arena d) A K)}
variable {x : Tensor (Arena d) A K}

omit [Fintype A] in
theorem total_mod_repair (base : ∀ a, f a ∈ W a) (total : (∑ a, f a) = x) (j : Fin k) :
    x - f j ∈ repairSpace W (Finset.univ.erase j) := by
  refine ⟨f,base,?_⟩
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ j),total]

theorem RankBarrier.target_outside (hard : RankBarrier f l p r)
    (free : ∀ a, FreeSpace (assemble (l a)) (W a)) (base : ∀ a, f a ∈ W a)
    (ne : i ≠ j) (hu : mass u ≤ p)
    (total : (∑ a, f a) = x) (H : T → Matrices (assemble (u ++ l i)) A)
    (small : operatorRank (repairSpace W (Finset.univ.erase j))
      (directions (assemble (u ++ l i)) H) < 2^r) :
    x ∉ JointResponse.pool (repairSpace W (Finset.univ.erase j))
      (directions (assemble (u ++ l i)) H) := by
  let z := assemble (u ++ l i)
  let S := repairSpace W (Finset.univ.erase j)
  let G := directions z H
  let P := JointResponse.pool S G
  intro inside
  have surv : x - f j ∈ P := (show S ≤ P from le_sup_left) (total_mod_repair base total j)
  have mem : f j ∈ P := by simpa using P.sub_mem inside surv
  let v := fun _ : Empty => (0 : Tensor (Arena d) A K)
  have h := hard.pool_lower free base ne hu G
    (fun t M => ⟨Function.update (H t.1) t.2 M,rfl⟩) v (fun b => nomatch b)
    (by simpa using mem)
  have zero := residualRank_le P v
  rw [Fintype.card_empty] at zero
  exact small.not_ge (h.trans (by simpa only [Nat.add_zero] using Nat.add_le_add_left zero (operatorRank S G)))

omit [Fintype A] in
theorem test_interaction_sum {z : Format (Arena d) K}
    (S : Submodule K (Tensor (Arena d) A K)) (H : T → Matrices z A)
    (w : Module.Dual K (Tensor (Arena d) A K)) (one : w x = 1)
    (kill : JointResponse.pool S (directions z H) ≤ LinearMap.ker w)
    (L : J → Matrices z A) (pick : J → T) (diff : x - ∑ b, decode z (L b) ∈ S) :
    (∑ b, w (interaction z (H (pick b)) (L b))) = 1 := by
  let P := JointResponse.pool S (directions z H)
  have val (b : J) : w (interaction z (H (pick b)) (L b)) = w (decode z (L b)) := by
    have h := (Submodule.Quotient.eq P).mp (interaction_mod z S H (pick b) (L b))
    exact sub_eq_zero.mp ((map_sub ..).symm.trans (LinearMap.mem_ker.mp (kill h)))
  have h := LinearMap.mem_ker.mp (kill ((show S ≤ P from le_sup_left) diff))
  rw [map_sub,one,map_sum] at h
  exact (Finset.sum_congr rfl fun b _ => val b).trans (sub_eq_zero.mp h).symm

theorem RankBarrier.target_test (hard : RankBarrier f l p r)
    (free : ∀ a, FreeSpace (assemble (l a)) (W a)) (base : ∀ a, f a ∈ W a)
    (ne : i ≠ j) (hu : mass u ≤ p)
    (total : (∑ a, f a) = x) (H : T → Matrices (assemble (u ++ l i)) A)
    (small : operatorRank (repairSpace W (Finset.univ.erase j))
      (directions (assemble (u ++ l i)) H) < 2^r) :
    let z := assemble (u ++ l i)
    let S := repairSpace W (Finset.univ.erase j)
    ∃ w : Module.Dual K (Tensor (Arena d) A K), w x = 1 ∧
      JointResponse.pool S (directions z H) ≤ LinearMap.ker w ∧
      ∀ (B : Type) [Fintype B] (L : B → Matrices z A) (pick : B → T),
        f j - ∑ b, decode z (L b) ∈ S →
        (∑ b, w (interaction z (H (pick b)) (L b))) = 1 := by
  let z := assemble (u ++ l i)
  let S := repairSpace W (Finset.univ.erase j)
  let P := JointResponse.pool S (directions z H)
  obtain ⟨v,nz,sub⟩ := Submodule.exists_le_ker_of_notMem
    (hard.target_outside free base ne hu total H small)
  let w : Module.Dual K (Tensor (Arena d) A K) := (v x)⁻¹ • v
  have one : w x = 1 := inv_mul_cancel₀ nz
  have kill : P ≤ LinearMap.ker w := by
    intro y hy
    exact LinearMap.mem_ker.mpr (by simp [w,LinearMap.mem_ker.mp (sub hy)])
  refine ⟨w,one,kill,?_⟩
  intro B inst L pick diff
  have h := S.add_mem (total_mod_repair base total j) diff
  rw [sub_add_sub_cancel] at h
  exact test_interaction_sum S H w one kill L pick h

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
