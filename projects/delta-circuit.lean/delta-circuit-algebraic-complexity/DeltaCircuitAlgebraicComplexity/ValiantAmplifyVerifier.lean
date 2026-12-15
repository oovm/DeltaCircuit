import DeltaCircuitAlgebraicComplexity.ValiantAmplifyFamily

/-! The new variables stay visible and the Boolean witness set is unchanged. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
open MvPolynomial Finset
open scoped Classical

open LowDegree
variable {σ W I A K : Type} [Field K] [Fintype I] [Fintype A] [Fintype W]

def repack : Input (σ ⊕ W) I A → Input σ I A ⊕ W
  | .inl (.inl x) => .inl (.inl x)
  | .inl (.inr w) => .inr w
  | .inr z => .inl (.inr z)

theorem boolean_tag (I A : Type) [Fintype I] [Fintype A] (q : MvPolynomial (σ ⊕ W) K) :
    booleanSum (rename repack (tag I A q)) = tag I A (booleanSum q) := by
  let f (e : W → Bool) : σ ⊕ W → MvPolynomial σ K :=
    Sum.elim X (fun i => C (if e i then 1 else 0))
  let g (e : W → Bool) : Input σ I A ⊕ W → MvPolynomial (Input σ I A) K :=
    Sum.elim X (fun i => C (if e i then 1 else 0))
  have h (e : W → Bool) : (g e ∘ repack) ∘ Sum.inl =
      (rename (Sum.inl : σ → Input σ I A)) ∘ f e := by
    funext x
    cases x <;> simp [g,f,repack]
  change (∑ e : W → Bool, bind₁ (g e) (rename repack (tag I A q))) =
    tag I A (∑ e : W → Bool, bind₁ (f e) q)
  conv_rhs => rw [tag,map_sum,sum_mul]
  apply sum_congr rfl
  intro e _
  rw [bind₁_rename,tag,map_mul,bind₁_rename,h,rename_bind₁,map_prod]
  simp [g,repack,Function.comp_def]

theorem encode_vnp {p : Family K} (hp : p ∈ VNP K) : encoded p ∈ VNP K := by
  obtain ⟨adm,W,fin,q,b,circuit,ok⟩ := hp
  let src : Family K := ⟨fun n => p.vars n ⊕ W n,fun _ => inferInstance,q⟩
  have top : encoded src ∈ VP K := encode_vp circuit
  let u : ∀ n, MvPolynomial ((encoded p).vars n ⊕ W n) K :=
    fun n => rename repack (tag (Group n) (Letter n) (q n))
  refine ⟨admissible adm,W,fin,u,b,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · change Bounded (fun n => Fintype.card ((encoded p).vars n ⊕ W n))
    simp only [Fintype.card_sum]
    exact bounded_add (admissible adm).1 b
  · obtain ⟨a,d,t⟩ := top.1.2
    exact ⟨a,d,fun n => (totalDegree_rename_le repack _).trans (t n)⟩
  · obtain ⟨a,d,t⟩ := top.2
    exact ⟨a,d,fun n => (stable_program K .circuit).rename (t n) repack⟩
  · intro n
    exact (boolean_tag (Group n) (Letter n) (q n)).trans
      (congrArg (tag (Group n) (Letter n)) (ok n))

end DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
