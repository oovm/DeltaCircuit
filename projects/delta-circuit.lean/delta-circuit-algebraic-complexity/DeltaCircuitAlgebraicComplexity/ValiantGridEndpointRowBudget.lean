import DeltaCircuitAlgebraicComplexity.ValiantGridJointRowPrice

/-! Mismatch rows and the independent matched responses both draw on
the same endpoint ranks. Only rows selected by the read bit are counted. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K A : Type} [Field K] [Fintype A] {e : Fin d}
  {x : Tensor (Arena d) A K} {f : Fin k → Tensor (Arena d) A K}
  {p q B : ℝ} {read : A → Bool} {F : Arena d → A → A}

omit [Fintype A] in
theorem jointRows_keep (e : Fin d) (read : A → Bool) (s b : Bool)
    (u : Fin k → Tensor (Arena d) A K) :
    jointRows (tipAt e s) (fun i => keepEnds e read {s} b (u i)) ≤ jointRows (tipAt e s) u := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,v⟩,rfl⟩
  change legRow (tipAt e s) v (keepEnds e read {s} b (u i)) ∈ jointRows (tipAt e s) u
  have row : legRow (tipAt e s) v (keepEnds e read {s} b (u i)) =
      if read v = b then legRow (tipAt e s) v (u i) else 0 := by
    funext y
    change keepEnds e read {s} b (u i) (Function.update y (tipAt e s) v) = _
    rw [keep_one,Function.update_self]
    split <;> rfl
  rw [row]
  split
  · exact Submodule.subset_span ⟨(i,v),rfl⟩
  · exact Submodule.zero_mem _

theorem MatchedIndependent.row_budget [Nonempty A] {s b : Bool}
    (h : MatchedIndependent e read f s b) [Fintype {v // read v = b}]
    (z : Fin k → Format (Arena d) K) (loc : ∀ i, Locally (z i) (box (f i))) :
    let u := fun i => keepEnds e read {!s} b (f i)
    let g := fun i => keepEnds e read {s} (!b) (u i)
    let m := Fintype.card {v // read v = b}
    k + m * Module.finrank K (jointRows (tipAt e s) g) ≤
      m * ∑ i, levelRank (atLeg (tipAt e s)) 1 (z i) := by
  let u := fun i => keepEnds e read {!s} b (f i)
  let a := fun i => keepEnds e read {s} b (u i)
  let g := fun i => keepEnds e read {s} (!b) (u i)
  let m := Fintype.card {v // read v = b}
  have split := row_quotient_price (tipAt e s) a g u
    (jointRows_keep e read s b u) (jointRows_keep e read s (!b) u)
  have price := jointRows_price (tipAt e s) u z
    (fun i => (loc i).comp (keepEnds_local e read {!s} b (f i)))
  have total := Nat.mul_le_mul_left m (split.trans price)
  rw [Nat.mul_add] at total
  exact (Nat.add_le_add_right h.capacity _).trans total

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
