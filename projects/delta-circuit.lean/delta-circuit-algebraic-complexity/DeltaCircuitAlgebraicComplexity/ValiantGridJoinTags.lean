import DeltaCircuitAlgebraicComplexity.ValiantGridEventualDiscount

/-! Two shared bits can be fused at any common site by rejecting
unequal labels there. No global test or extra summand is needed. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal
variable {d : ℕ} {K : Type} [Field K] {p q c : ℝ}
  {x y : Format (Arena d) K} {S T : Arena d → Prop}

def tag (K : Type) [Field K] (S : Arena d → Prop) : Format (Arena d) K :=
  box (array K (share false S))

theorem Single.image (h : Single c x p) (f : Locally x y) : Single c y p := by
  obtain ⟨z,s,a⟩ := h
  exact ⟨z,s,a.comp f⟩

theorem Supply.as_single (a : Supply d K c x p) : Single c x p := by
  have e : Single c (oneBox (Arena d) K) 1 := ⟨_,.empty,.id _⟩
  have h := e.adjoin a
  rw [mul_one] at h
  exact h.image (.rename (Equiv.punitProd _).symm (fun _ => (one_mul _).symm))

theorem tag_union (K : Type) [Field K] (i : Arena d) (a : S i) (b : T i) :
    Locally ((tag K S).pair (tag K T)) (tag K (fun j => S j ∨ T j)) := by
  classical
  let pick (j : Arena d) (x : Bool × Bool) := if S j then x.1 else x.2
  let L (j : Arena d) (x : Bool × Bool) (y : Bool) : K :=
    if (j = i → x.1 = x.2) ∧ pick j x = y then 1 else 0
  change Restricts (tensor (array K (share false S)) (array K (share false T)))
    (array K (share false (fun j => S j ∨ T j)))
  refine ⟨L,?_⟩
  funext y
  rw [← array_pair,action_array,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single r]
  · have eq (j : Arena d) : L j (pair (share false S) (share false T) (r,r) j) (y j) =
        if share false (fun z => S z ∨ T z) r j = y j then 1 else 0 := by
      by_cases h : j = i
      · subst j; simp [L,pick,pair,share,a,b]
      by_cases hs : S j <;> by_cases ht : T j <;> simp [L,pick,pair,share,h,hs,ht]
    simp_rw [eq]
    rw [Fintype.prod_ite_zero]
    simp [funext_iff]
  · intro s _ diff
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [L,pair,share,a,b,Ne.symm diff])
  · simp

def Tagged (K : Type) [Field K] (S : Arena d → Prop) : Prop :=
  ∃ p : ℝ, Single 1 (tag K S) p

theorem Tagged.join (h : Tagged K S) (k : Tagged K T)
    (i : Arena d) (a : S i) (b : T i) : Tagged K (fun j => S j ∨ T j) := by
  obtain ⟨_,l⟩ := h
  obtain ⟨_,r⟩ := k
  exact ⟨_,(l.pair r).image (tag_union K i a b)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
