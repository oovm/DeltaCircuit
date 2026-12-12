import DeltaCircuitAlgebraicComplexity.ValiantCutWeights

/-! Renumbering each local alphabet permutes the rows and columns.
Use it to peel one tensor at a time from an arbitrary finite bundle. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
open Matrix

variable {L R I A B K : Type} [Field K] [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] [Fintype A] (e : L ⊕ R ≃ I)

omit [Fintype L] [DecidableEq L] in
theorem renumber [Fintype B] (h : A ≃ B) (f : Tensor I A K) (g : Tensor I B K)
    (eq : ∀ x, f x = g (fun i => h (x i))) : value e f = value e g := by
  let l := (Equiv.refl L).arrowCongr h
  let r := (Equiv.refl R).arrowCongr h
  have m : flat e f = (flat e g).submatrix l r := by
    ext x y
    change f (join e x y) = g (join e (l x) (r y))
    rw [eq]
    apply congrArg g
    funext i
    unfold join
    cases e.symm i <;> rfl
  unfold value
  rw [m, Matrix.rank_submatrix]

theorem finite_product {n : ℕ} (f : Fin n → Tensor I A K) :
    value e (bundle f) = ∏ i, value e (f i) := by
  induction n with
  | zero =>
    let h : (Fin 0 → A) ≃ Unit := Fintype.equivOfCardEq (by simp)
    rw [renumber e h (bundle f) (fun _ => (1 : K)) (fun _ => by simp [bundle])]
    simp [unit_value]
  | succ n ih =>
    let h := (Fin.consEquiv (fun _ : Fin (n+1) => A)).symm
    let tail := fun i : Fin n => f i.succ
    have eq (x : I → Fin (n+1) → A) :
        bundle f x = tensor (f 0) (bundle tail) (fun i => h (x i)) := by
      unfold bundle tensor
      rw [Fin.prod_univ_succ]
      rfl
    rw [renumber e h _ _ eq, product, ih, Fin.prod_univ_succ]

theorem bundle_product {J : Type} [Fintype J] [DecidableEq J] (f : J → Tensor I A K) :
    value e (bundle f) = ∏ i, value e (f i) := by
  let k := Fintype.equivFin J
  let h := k.arrowCongr (Equiv.refl A)
  let t := fun i => f (k.symm i)
  have eq (x : I → J → A) : bundle f x = bundle t (fun i => h (x i)) := by
    unfold bundle
    exact (Fintype.prod_equiv k.symm _ _ fun _ => rfl).symm
  rw [renumber e h _ _ eq, finite_product]
  exact Fintype.prod_equiv k.symm _ _ fun _ => rfl

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
