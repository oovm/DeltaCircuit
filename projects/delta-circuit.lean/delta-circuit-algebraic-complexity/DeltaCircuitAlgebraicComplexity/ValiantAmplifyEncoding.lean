import DeltaCircuitAlgebraicComplexity.ValiantAmplifyTransfer
import DeltaCircuitAlgebraicComplexity.ValiantLocalWitness

/-! Adding the independent factors preserves every deterministic model at polynomial cost. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
open MvPolynomial Finset
open scoped Classical

variable {σ I A K : Type} [Field K]

theorem factors (I A : Type) [Fintype I] [Fintype A] :
    Formula (∏ i : I, ∑ a : A, (X (.inr (i,a)) : MvPolynomial (Input σ I A) K))
      (Fintype.card I * (Fintype.card A + 1)) := by
  rw [← card_univ]
  apply Formula.prod
  intro i _
  simpa using Formula.sum (s := 0) (univ : Finset A)
    (fun a => (X (.inr (i,a)) : MvPolynomial (Input σ I A) K))
    (fun _ _ => ⟨0,.leaf (.inr ⟨_,rfl⟩),le_rfl⟩)

def CanMultiply (M : Measure K) : Prop :=
  ∀ {σ : Type} {p q : MvPolynomial σ K} {s t}, M p s → Formula q t → M (p*q) (s+2*t+2)

theorem tree_multiply (K : Type) [Field K] : CanMultiply (K := K) Formula := by
  rintro _ _ _ _ _ ⟨_,u,h⟩ ⟨_,v,g⟩
  exact ⟨_,u.mul v,by omega⟩

theorem program_multiply (K : Type) [Field K] (m : Mode) :
    CanMultiply (K := K) (Computes m) := by
  intro σ p q s t small tree
  cases m with
  | branch =>
    obtain ⟨S,n,r,out,le⟩ := small
    have base : {p | Atom p} ⊆ S := by
      clear out le
      induction r with
      | initial => exact le_rfl
      | extend _ e ih => cases e <;> exact ih.trans (Set.subset_insert ..)
    obtain ⟨_,tr,h⟩ := tree
    obtain ⟨_,_,run,_,ok,cost⟩ := tr.thread r (fun _ a => base a) out
    exact ⟨_,_,run,ok,by omega⟩
  | circuit =>
    obtain ⟨_,_,r,out,h⟩ := small
    obtain ⟨_,_,u,yes,g⟩ := branch_to_circuit tree.toBranch
    exact ⟨_,_,(append_run r u).extend (.mul (.inr out) (.inl yes) (.inl rfl)),
      Set.mem_insert ..,by omega⟩

theorem Stable.rename {M : Measure K} (h : Stable M) {p : MvPolynomial σ K} {s}
    (hp : M p s) {τ : Type} (f : σ → τ) : M (MvPolynomial.rename f p) s := by
  have eq : (bind₁ (fun x => X (f x)) : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) =
      MvPolynomial.rename f := by
    apply algHom_ext
    intro x
    simp
  rw [← eq]
  exact h.project hp (fun x => .inr ⟨_,rfl⟩)

def overhead (r w : ℕ) := 2*(r*(w+1))+2

theorem Stable.encode {M : Measure K} (h : Stable M) (mul : CanMultiply M)
    {p : MvPolynomial σ K} {s} (hp : M p s) (I A : Type) [Fintype I] [Fintype A] :
    M (tag I A p) (s+overhead (Fintype.card I) (Fintype.card A)) := by
  unfold tag overhead
  rw [← Nat.add_assoc]
  exact mul (h.rename hp Sum.inl) (factors I A)

theorem degree (p : MvPolynomial σ K) (I A : Type) [Fintype I] [Fintype A] :
    (tag I A p).totalDegree ≤ p.totalDegree + (Fintype.card I*(Fintype.card A+1)+1) := by
  unfold tag
  exact (totalDegree_mul _ _).trans
    (Nat.add_le_add (totalDegree_rename_le _ _) (factors I A).degree_bound)

end DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
