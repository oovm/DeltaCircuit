import DeltaCircuitAlgebraicComplexity.ValiantGridWeightedBarrier

/-! Local evaluation and a linear combination at one site. Both are
ordinary decoder actions and can therefore be composed with any source. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {A B K I : Type} [Field K] [Fintype A] [Fintype B]
  {z : Format (Arena d) K}

def evaluateAt (u : Arena d → B → A) (f : Tensor (Arena d) A K) : Tensor (Arena d) B K :=
  fun y => f (fun i => u i (y i))

def mixAt (p : Arena d) (v : A → K) (f : Tensor (Arena d) A K) : Tensor (Arena d) A K :=
  fun y => ∑ a, v a * f (Function.update y p a)

theorem evaluate_local (u : Arena d → B → A) (f : Tensor (Arena d) A K) :
    Locally (box f) (box (evaluateAt u f)) := by
  classical
  refine ⟨fun i a b => if a = u i b then 1 else 0,?_⟩
  funext y
  change (∑ x, f x * ∏ i, if x i = u i (y i) then (1 : K) else 0) = f (fun i => u i (y i))
  rw [Finset.sum_eq_single (fun i => u i (y i))]
  · simp
  · intro x _ ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]),mul_zero]
  · simp

theorem mix_local (p : Arena d) (v : A → K) (f : Tensor (Arena d) A K) :
    Locally (box f) (box (mixAt p v f)) := by
  classical
  let L (i : Arena d) (a b : A) : K := if i = p then v a else if a = b then 1 else 0
  refine ⟨L,?_⟩
  change action f L = mixAt p v f
  funext y
  change (∑ x, f x * ∏ i, L i (x i) (y i)) = ∑ a, v a * f (Function.update y p a)
  let h (x : Arena d → A) := f x * ∏ i, L i (x i) (y i)
  have term (a : A) : h (Function.update y p a) = v a * f (Function.update y p a) := by
    unfold h
    rw [Finset.prod_eq_single p]
    · simp [L,mul_comm]
    · intro i _ ne
      simp [L,ne,Function.update_of_ne]
    · simp
  have split (x : Arena d → A) : h x = ∑ a, if x p = a then h x else 0 := by simp
  change ∑ x, h x = _
  rw [Finset.sum_congr rfl (fun x _ => split x),Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (Function.update y p a)]
  · simp [term]
  · intro x _ ne
    split
    · rename_i eq
      obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
      have ip : i ≠ p := by rintro rfl; simp [eq] at hi
      rw [Function.update_of_ne ip] at hi
      unfold h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [L,ip,hi]),mul_zero]
    · rfl
  · simp

omit [Fintype B] in
theorem mix_sum (p : Arena d) (v : A → K) (s : Finset I) (f : I → Tensor (Arena d) A K) :
    mixAt p v (∑ a ∈ s, f a) = ∑ a ∈ s, mixAt p v (f a) := by
  funext y
  simp only [mixAt,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem cancel_site (i : Fin d) (f : Tensor (Arena d) A K)
    (lt : levelRank (isolateTip i) 1 (box f) < Fintype.card A) :
    ∃ (v : A → K) (b : A), v b = 1 ∧ mixAt (tipAt i true) v f = 0 := by
  let : Nonempty A := Fintype.card_pos_iff.mp ((Nat.zero_le _).trans_lt lt)
  let w := fun (a : A) (y : Arena d → A) => Function.update y (tipAt i true) a
  have le := read_rank (y := box f) (f := f) (Locally.id (box f)) (isolateTip i) 1 w (by
    intro a r r' s hs
    have e : s = tipAt i true := by by_contra h; simp [isolateTip,h] at hs
    change Function.update r (tipAt i true) a s = Function.update r' (tipAt i true) a s
    simp [e]) (by
    intro a a' r s hs
    have e : s ≠ tipAt i true := by intro h; simp [isolateTip,h] at hs
    change Function.update r (tipAt i true) a s = Function.update r (tipAt i true) a' s
    rw [Function.update_of_ne e,Function.update_of_ne e])
  obtain ⟨v,b,vb,zero⟩ := slice_kernel _ (le.trans_lt lt)
  exact ⟨v,b,vb,funext zero⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
