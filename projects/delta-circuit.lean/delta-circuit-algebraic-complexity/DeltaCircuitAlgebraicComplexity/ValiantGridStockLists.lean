import DeltaCircuitAlgebraicComplexity.ValiantGridSignalKinds

/-! A stock is a list of receiver sets. Componentwise dominance of
multiplicities is implemented by actual local maps, not a rank test. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K] {p : ℝ} {x : Format (Arena d) K}
  {l r : List (Kind d K)}

def assemble : List (Kind d K) → Format (Arena d) K
  | [] => oneBox _ _
  | a :: t => (assemble t).pair a.item

def mass (l : List (Kind d K)) := (l.map Kind.weight).sum

theorem buy_list (l : List (Kind d K)) : Stock d K 1 (assemble l) (Real.exp (mass l)) := by
  induction l with
  | nil => simp only [mass,List.map_nil,List.sum_nil,Real.exp_zero]; exact .empty
  | cons a l ih =>
    rw [show mass (a::l) = Real.log a.price + mass l by rfl, Real.exp_add, Real.exp_log a.buy.pos]
    exact .push ih a.buy

theorem Stock.as_list (s : Stock d K 1 x p) :
    ∃ l : List (Kind d K), assemble l = x ∧ mass l = Real.log p := by
  induction s with
  | empty => exact ⟨[],rfl,by simp [mass]⟩
  | @push u v a b t h ih =>
    obtain ⟨l,rfl,eq⟩ := ih
    obtain ⟨i,rfl,rfl⟩ := h.classify
    refine ⟨i::l,rfl,?_⟩
    rw [Real.log_mul h.pos.ne' t.pos.ne',← eq]
    rfl

theorem permute_list (h : l.Perm r) : Locally (assemble l) (assemble r) := by
  induction h with
  | nil => exact .id _
  | cons a _ ih => exact ih.product (.id a.item)
  | swap a b l =>
    let v := assemble l
    exact .rename ((Equiv.prodAssoc v.alphabet a.item.alphabet b.item.alphabet).trans
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc v.alphabet b.item.alphabet a.item.alphabet).symm))
      (fun _ => mul_right_comm _ _ _)
  | trans _ _ i j => exact i.comp j

theorem omit_list (h : l.Sublist r) : Locally (assemble r) (assemble l) := by
  induction h with
  | slnil => exact .id _
  | @cons l r a _ ih =>
    exact (ih.product a.buy.discard).comp
      (.rename (Equiv.prodPUnit (assemble l).alphabet).symm (fun _ => (mul_one _).symm))
  | cons_cons a _ ih => exact ih.product (.id a.item)

theorem cover_list (h : ∀ a, l.count a ≤ r.count a) :
    Locally (assemble r) (assemble l) := by
  obtain ⟨_,perm,sub⟩ := List.subperm_iff_count.mpr h
  exact (omit_list sub).comp (permute_list perm)

theorem mass_eq (l : List (Kind d K)) :
    mass l = ∑ a : Kind d K, (l.count a : ℝ) * a.weight := by
  rw [mass,Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro a _ ha
  rw [List.count_eq_zero_of_not_mem (by simpa using ha),Nat.cast_zero,zero_mul]

def batch (m : Kind d K → ℕ) :=
  (Finset.univ : Finset (Kind d K)).toList.flatMap fun a => List.replicate (m a) a

theorem count_batch (m : Kind d K → ℕ) (a : Kind d K) : (batch m).count a = m a := by
  rw [batch,List.count_flatMap,← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset]
  simp [List.count_replicate]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
