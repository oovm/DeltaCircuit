import DeltaCircuitAlgebraicComplexity.ValiantGridFreshLabels

/-! Subtract the baseline and every one-site difference. The remainder
need not itself be a local image, but has exactly the same quotient response. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open JointResponse
variable {d k r : ℕ} {K A J T : Type} [Field K] [Fintype A] [Fintype J] [Fintype T]
  {p : ℝ} {f : Fin k → Tensor (Arena d) A K} {l : Fin k → List (Kind d K)}
  {i j : Fin k} {u : List (Kind d K)}
  {W : Fin k → Submodule K (Tensor (Arena d) A K)}

def interaction (z : Format (Arena d) K) (H L : Matrices z A) :=
  decode z L - decode z H - ∑ s, pivot z H s (L s - H s)

omit [Fintype A] in
theorem Nearby.interaction_zero {z : Format (Arena d) K} {H L : Matrices z A}
    (h : Nearby H L) : interaction z H L = 0 := by
  obtain ⟨s,eq⟩ := h
  have upd : Function.update H s (L s) = L := by
    funext a
    by_cases ha : a = s
    · subst a; rw [Function.update_self]
    · rw [Function.update_of_ne ha,eq a ha]
  have val : pivot z H s (L s) = decode z L := congrArg (decode z) upd
  have old : pivot z H s (H s) = decode z H := pivot_base z H s
  unfold interaction
  rw [Finset.sum_eq_single s,map_sub,val,old,sub_self]
  · intro a _ ha
    rw [eq a ha,sub_self,map_zero]
  · simp

omit [Fintype A] in
theorem interaction_mod (z : Format (Arena d) K) (S : Submodule K (Tensor (Arena d) A K))
    (H : T → Matrices z A) (t : T) (L : Matrices z A) :
    let P := JointResponse.pool S (directions z H)
    P.mkQ (interaction z (H t) L) = P.mkQ (decode z L) := by
  let P := JointResponse.pool S (directions z H)
  have base : decode z (H t) ∈ P :=
    Nearby.absorbed S H (t := t) ⟨.inl (0,0),fun _ _ => rfl⟩
  have lin : (∑ s, pivot z (H t) s (L s - H t s)) ∈ P :=
    P.sum_mem fun s _ => pool_hit S (directions z H) (t,s) _
  apply (Submodule.Quotient.eq P).mpr
  unfold interaction
  convert P.neg_mem (P.add_mem base lin) using 1
  abel

omit [Fintype A] [Fintype J] in
theorem interaction_rank (z : Format (Arena d) K) (S : Submodule K (Tensor (Arena d) A K))
    (H : T → Matrices z A) (L : J → Matrices z A) (pick : J → T) :
    let P := JointResponse.pool S (directions z H)
    residualRank P (fun b => interaction z (H (pick b)) (L b)) =
      residualRank P (fun b => decode z (L b)) := by
  let P := JointResponse.pool S (directions z H)
  have eq : (P.mkQ ∘ fun b => interaction z (H (pick b)) (L b)) =
      (P.mkQ ∘ fun b => decode z (L b)) := funext fun b => interaction_mod z S H _ _
  dsimp only
  unfold residualRank
  rw [eq]

theorem RankBarrier.interaction_lower (hard : RankBarrier f l p r)
    (free : ∀ a, FreeSpace (assemble (l a)) (W a)) (base : ∀ a, f a ∈ W a)
    (ne : i ≠ j) (hu : mass u ≤ p)
    (L : J → Matrices (assemble (u ++ l i)) A)
    (diff : f j - ∑ b, decode (assemble (u ++ l i)) (L b) ∈ repairSpace W (Finset.univ.erase j))
    (H : T → Matrices (assemble (u ++ l i)) A) (pick : J → T) :
    let z := assemble (u ++ l i)
    let S := repairSpace W (Finset.univ.erase j)
    let G := directions z H
    2^r ≤ operatorRank S G + residualRank (JointResponse.pool S G)
      (fun b => interaction z (H (pick b)) (L b)) := by
  let z := assemble (u ++ l i)
  let S := repairSpace W (Finset.univ.erase j)
  let := z.finite
  have h := hard.pool_lower free base ne hu (directions z H)
    (fun t M => ⟨Function.update (H t.1) t.2 M,rfl⟩) (fun b => decode z (L b))
    (fun b => ⟨L b,rfl⟩) ((show S ≤ JointResponse.pool S (directions z H) from le_sup_left) diff)
  dsimp only
  rw [interaction_rank z S H L pick]
  exact h

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
