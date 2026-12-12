import DeltaCircuitAlgebraicComplexity.ValiantGridTests

/-! Put two tensors on disjoint alphabets of a common bit width.
Each summand is accessible by a local projection, even in positive
characteristic. No direct-sum law on numerical prices is needed. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
namespace Blocks
variable {I A B C K : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype A] [Fintype B] [Fintype C]

open scoped Classical in
def put (u : A ↪ C) (x : Tensor I A K) : Tensor I C K :=
  action x (fun _ a c => if u a = c then 1 else 0)

omit [Fintype C] in
theorem put_le (u : A ↪ C) (x : Tensor I A K) : Restricts x (put u x) := by
  classical
  exact ⟨_,rfl⟩

omit [Fintype C] in
theorem put_at (u : A ↪ C) (x : Tensor I A K) (y : I → A) :
    put u x (fun i => u (y i)) = x y := by
  classical
  unfold put action
  rw [Finset.sum_eq_single y]
  · simp
  · intro z _ ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · simp

omit [Fintype C] in
theorem put_ne (u : A ↪ C) {x : Tensor I A K} (hx : x ≠ 0) : put u x ≠ 0 := by
  intro h
  apply hx
  funext y
  rw [← put_at u x y, h]
  rfl

omit [Fintype A] in
theorem select (u : A ↪ C) (x : Tensor I C K) :
    Restricts x (fun y : I → A => x (fun i => u (y i))) := by
  classical
  refine ⟨fun _ c a => if c = u a then 1 else 0, ?_⟩
  funext y
  unfold action
  rw [Finset.sum_eq_single (fun i => u (y i))]
  · simp
  · intro z _ ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
  · simp

theorem price (P : Cost I K) (u : A ↪ C) (x : Tensor I A K) :
    P.val (put u x) = P.val x := by
  have r := select u (put u x)
  rw [show (fun y : I → A => put u x (fun i => u (y i))) = x from funext (put_at u x)] at r
  exact le_antisymm (P.mono (put_le u x)) (P.mono r)

variable [Nonempty I] {u : A ↪ C} {v : B ↪ C}

theorem recover (sep : ∀ a b, u a ≠ v b) (x : Tensor I A K) (y : Tensor I B K) :
    Restricts (put u x + put v y) x := by
  have other (a : I → A) : put v y (fun i => u (a i)) = 0 := by
    unfold put action
    obtain ⟨i⟩ := ‹Nonempty I›
    exact Finset.sum_eq_zero fun b _ => by
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (sep _ _).symm), mul_zero]
  simpa only [Pi.add_apply, put_at, other, add_zero] using select u (put u x + put v y)

theorem sum_ne (sep : ∀ a b, u a ≠ v b) {x : Tensor I A K} (hx : x ≠ 0)
    (y : Tensor I B K) : put u x + put v y ≠ 0 := by
  obtain ⟨L,h⟩ := recover sep x y
  intro z
  apply hx
  rw [← h, z]
  funext a
  simp [action]

theorem max_price (P : Cost I K) (sep : ∀ a b, u a ≠ v b) (x : Tensor I A K)
    (y : Tensor I B K) :
    max (P.val x) (P.val y) ≤ P.val (put u x + put v y) := by
  apply max_le
  · exact P.mono (recover sep x y)
  · rw [add_comm]
    exact P.mono (recover (fun b a => (sep a b).symm) y x)

theorem split_width (n : ℕ) :
    ∃ (u : Fin (2^(2*n)) ↪ Fin (2^(2*n+1))) (v : Fin (2^n) ↪ Fin (2^(2*n+1))),
      ∀ a b, u a ≠ v b := by
  let e : Bool × Fin (2^(2*n)) ≃ Fin (2^(2*n+1)) :=
    Fintype.equivOfCardEq (by simp [pow_succ, Nat.mul_comm])
  let j := Fin.castLEEmb (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ 2*n))
  refine ⟨⟨fun a => e (false,a), fun _ _ h => congrArg Prod.snd (e.injective h)⟩,
    ⟨fun b => e (true,j b), fun _ _ h => j.injective (congrArg Prod.snd (e.injective h))⟩, ?_⟩
  exact fun a b h => Bool.false_ne_true (congrArg Prod.fst (e.injective h))

end Blocks
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
