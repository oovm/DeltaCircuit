import DeltaCircuitAlgebraicComplexity.ValiantLayerTransfer

/-!
A strict width hierarchy over every field. The weak side may sum a
polynomial number of programs, each with its own order and affine labels.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.LayerProgram
open MvPolynomial Finset Address LowDegree

variable {K : Type} [Field K] {r s n : ℕ}

abbrev Polys (K : Type) [Field K] := ∀ n, MvPolynomial (Vars n) K

/-- Every summand chooses its own width, order, endpoints and transition labels. -/
def Term (r : ℕ) (p : MvPolynomial (Vars n) K) : Prop :=
  ∃ k ≤ r, ∃ (w : Labels (Slot n) (Fin (n+1)) (Fin k) K)
    (l : List (Slot n)) (a b : Fin k), l.Perm (slots n) ∧ p = run w l a b

def Width (K : Type) [Field K] (r : ℕ) : Set (Polys K) :=
  {p | ∃ u : ℕ → ℕ, Bounded u ∧ ∀ n, ∃ (m : ℕ) (q : Fin m → MvPolynomial (Vars n) K),
    m ≤ u n ∧ (∀ i, Term r (q i)) ∧ p n = ∑ i, q i}

theorem mono (h : r ≤ s) : Width K r ⊆ Width K s := by
  rintro p ⟨u,hu,all⟩
  refine ⟨u,hu,fun n => ?_⟩
  obtain ⟨m,q,c,t,e⟩ := all n
  refine ⟨m,q,c,fun i => ?_,e⟩
  obtain ⟨k,hk,rest⟩ := t i
  exact ⟨k,hk.trans h,rest⟩

theorem Term.split {p : MvPolynomial (Vars n) K} (t : Term r p) :
    Split (fun x y => table p x y) (r^(n+2)) := by
  obtain ⟨k,le,w,l,a,b,ord,rfl⟩ := t
  obtain ⟨B,inst,f,g,c,eq⟩ := transfer w l ord a b
  rw [Fintype.card_fin] at c
  exact ⟨B,inst,f,g,c.trans (Nat.pow_le_pow_left le _),eq⟩

theorem to_channels {p : Polys K} (h : p ∈ Width K r) :
    (fun n => table (p n)) ∈ Channels K r := by
  obtain ⟨u,hu,all⟩ := h
  apply split_channels (bounded_mul hu (constant r))
  intro n
  obtain ⟨m,q,c,t,e⟩ := all n
  obtain ⟨B,inst,f,g,size,eq⟩ :=
    split_sum (fun i x y => table (q i) x y) (fun i => (t i).split)
  refine ⟨B,inst,f,g,size.trans ?_,fun x y => ?_⟩
  · rw [Fintype.card_fin,pow_succ' r (n+1),← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c)
  · simpa only [e,table,Matrix.of_apply,coeff_sum] using eq x y

def exampleFamily (K : Type) [Field K] (r : ℕ) : Polys K :=
  fun n => Compressed.candidate K (reduce r n)

theorem upper (K : Type) [Field K] (r : ℕ) : exampleFamily K r ∈ Width K (r+1) := by
  refine ⟨_,constant 1,fun n => ⟨1,fun _ => exampleFamily K r n, le_rfl,fun _ => ?_,by simp⟩⟩
  exact ⟨r+1,le_rfl,labels K _ (reduce r n),slots n,_,_,List.Perm.refl _,
    (compressed_eq K (reduce r n) (slots n) 0 0).symm⟩

theorem lower (K : Type) [Field K] (r : ℕ) (hr : 0 < r) :
    exampleFamily K r ∉ Width K r :=
  fun small => witness_lower K r hr (to_channels small)

theorem strict (K : Type) [Field K] (r : ℕ) (hr : 0 < r) :
    Width K r ⊂ Width K (r+1) :=
  ⟨mono (Nat.le_succ _),fun reverse => lower K r hr (reverse (upper K r))⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.LayerProgram
