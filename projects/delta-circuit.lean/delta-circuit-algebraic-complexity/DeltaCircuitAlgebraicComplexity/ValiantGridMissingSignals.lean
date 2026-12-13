import DeltaCircuitAlgebraicComplexity.ValiantGridJointRepair

/-! Compute the exact missing multiset of receiver sets. Fixing its labels
leaves actual local images of the retained stock, even in positive characteristic. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K A : Type} [Field K] [Fintype A]

def missingList (l u : List (Kind d K)) :=
  batch (fun a => u.count a - l.count a)

theorem missing_mass (l u : List (Kind d K)) : mass (missingList l u) = refill l u := by
  rw [mass_eq,refill]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [missingList,count_batch]
  unfold spent
  rcases le_total (l.count a) (u.count a) with h | h
  · rw [Nat.cast_sub h,sub_mul,max_eq_left (sub_nonneg.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) a.nonneg))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_mul,max_eq_right (sub_nonpos.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) a.nonneg))]

theorem missing_cover (l u : List (Kind d K)) :
    Locally (assemble (missingList l u ++ l)) (assemble u) := by
  apply cover_list
  intro a
  rw [List.count_append,missingList,count_batch]
  omega

theorem split_item (z : Format (Arena d) K) (a : Kind d K)
    {f : Tensor (Arena d) A K} (h : Locally (z.pair a.item) (box f)) :
    ∃ g : Bool → Tensor (Arena d) A K, (∑ b, g b) = f ∧ ∀ b, Locally z (box (g b)) := by
  classical
  let := z.finite
  let w := share false (fun i => i ∈ a.val)
  change Restricts (tensor z.data (array K w)) f at h
  obtain ⟨L,rfl⟩ := h
  let M (b : Bool) (i : Arena d) (x : z.alphabet) (y : A) := L i (x,w b i) y
  refine ⟨fun b => action z.data (M b),?_,fun b => ⟨M b,rfl⟩⟩
  funext y
  rw [Finset.sum_apply]
  let e := Equiv.arrowProdEquivProdArrow (Arena d) (fun _ => z.alphabet) (fun _ => Bool)
  unfold action
  rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (∑ b, z.data v * ∏ i, L i (v i,w b i) (y i)) =
    ∑ u : Arena d → Bool, z.data v * array K w u * ∏ i, L i (v i,u i) (y i)
  simp only [array,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp [mul_ite,ite_mul]

theorem expand_missing (l t : List (Kind d K)) {f : Tensor (Arena d) A K}
    (h : Locally (assemble (t ++ l)) (box f)) :
    ∃ g : Fin (2^t.length) → Tensor (Arena d) A K,
      (∑ b, g b) = f ∧ ∀ b, Locally (assemble l) (box (g b)) := by
  classical
  induction t generalizing f with
  | nil =>
    rw [List.length_nil,pow_zero]
    exact ⟨fun _ => f,Fin.sum_univ_one _,fun _ => h⟩
  | cons a t ih =>
    obtain ⟨g,sum,maps⟩ := split_item (assemble (t ++ l)) a h
    choose v total loc using fun b => ih (maps b)
    let e := Fintype.equivOfCardEq (α := Fin (2^(a::t).length))
      (β := Bool × Fin (2^t.length)) (by simp [pow_succ'])
    let F := fun b : Bool × Fin (2^t.length) => v b.1 b.2
    refine ⟨F ∘ e,?_,fun b => loc _ _⟩
    rw [show (∑ b, (F ∘ e) b) = ∑ b, F b from Equiv.sum_comp e F,Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun b _ => total b).trans sum

theorem expand_against (l u : List (Kind d K)) {f : Tensor (Arena d) A K}
    (h : Locally (assemble u) (box f)) :
    ∃ g : Fin (2^(missingList l u).length) → Tensor (Arena d) A K,
      (∑ b, g b) = f ∧ ∀ b, Locally (assemble l) (box (g b)) :=
  expand_missing l _ ((missing_cover l u).comp h)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
