import DeltaCircuitAlgebraicComplexity.ValiantGridWindowReadout

/-! Mask every branch by the same product of local constraints before
testing. This preserves cancellations and pays only for admissible rows. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d r k : ℕ} {K A B : Type} [Field K] [Fintype A] [Fintype B]
  {p q L : ℝ} {x : Tensor (Arena d) A K} {y : Tensor (Arena d) B K}
  {f : Fin k → Tensor (Arena d) (A × B) K}

open scoped Classical in
def trimPrefix (P : Arena d → A → Prop) (z : Tensor (Arena d) (A × B) K) :
    Tensor (Arena d) (A × B) K :=
  fun a => if ∀ i, P i (a i).1 then z a else 0

omit [Fintype A] [Fintype B] in
theorem trim_total (sum : (∑ i, f i) = tensor x y) (P : Arena d → A → Prop)
    (support : ∀ a, x a ≠ 0 → ∀ i, P i (a i)) :
    (∑ i, trimPrefix P (f i)) = tensor x y := by
  classical
  funext a
  have eq := congrFun sum a
  rw [Finset.sum_apply] at eq ⊢
  by_cases ok : ∀ i, P i (a i).1
  · simpa only [trimPrefix,ite_eq_left ok] using eq
  · have zero : x (fun i => (a i).1) = 0 := by_contra fun ne => ok (support _ ne)
    simp only [trimPrefix,ite_eq_right ok,Finset.sum_const_zero,tensor,zero,zero_mul]

theorem Within.trim {z : Tensor (Arena d) (A × B) K} (w : Within 1 p z)
    (P : Arena d → A → Prop) : Within 1 p (trimPrefix P z) := by
  classical
  obtain ⟨s,t,h,le,loc⟩ := w
  refine ⟨s,t,h,le,loc.comp (restore_rows (fun i a => P i a.1) ?_ ?_)⟩
  · intro a ne
    by_contra out
    exact ne (ite_eq_right out)
  · intro a ok
    exact (ite_eq_left ok).symm

theorem Within.trim_test {z : Tensor (Arena d) (A × B) K} (h : Within 1 p z)
    (P : Arena d → A → Prop) (bit : Single 1 (allBit d K) q) (site : Arena d)
    [Fintype {a : Arena d → A // ∀ i, P i (a i)}]
    (count : Fintype.card {a : Arena d → A // ∀ i, P i (a i)} ≤ 2^r)
    (v : Module.Dual K (Tensor (Arena d) A K)) :
    Within 1 (q^r*p) (Grid.prefixTest v (trimPrefix P z)) := by
  classical
  let S := {a : Arena d → A // ∀ i, P i (a i)}
  obtain ⟨s,t,buy,le,loc⟩ := h
  have w : Single 1 (box z) t := ⟨s,buy,loc⟩
  let g (a : S) := v (Pi.single a.val 1) • evaluateAt (fun j b => (a.val j,b)) z
  have eq : Grid.prefixTest v (trimPrefix P z) = ∑ a, g a := by
    funext b
    have split : columnAt (trimPrefix P z) b =
        ∑ a : S, columnAt z b a.val • Pi.single a.val (1 : K) := by
      funext a
      rw [Finset.sum_apply]
      by_cases ok : ∀ i, P i (a i)
      · rw [Finset.sum_eq_single (⟨a,ok⟩ : S)]
        · simp only [columnAt,trimPrefix,ite_eq_left ok,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
        · intro u _ ne
          have diff : a ≠ u.val := fun e => ne (Subtype.ext e.symm)
          simp [diff]
        · simp
      · have diff (u : S) : a ≠ u.val := fun e => ok (e.symm ▸ u.property)
        simp only [columnAt,trimPrefix,ite_eq_right ok,Pi.smul_apply,Pi.single_apply,
          diff,↓reduceIte,smul_zero,Finset.sum_const_zero]
    change v (columnAt (trimPrefix P z) b) = _
    rw [split,map_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul]
    exact mul_comm _ _
  let e := (Fintype.equivFin S).symm
  rw [eq,← Equiv.sum_comp e g]
  obtain ⟨s',b,m⟩ := w.select_indices bit count (g ∘ e)
    (fun j => local_scaled_read site _ _ z)
  exact ⟨s',_,b,mul_le_mul_of_nonneg_left le (pow_pos bit.pos r).le,m⟩

theorem tested_of_rows (sum : (∑ i, f i) = tensor x y) (w : ∀ i, Within 1 p (f i))
    (fit : FitsRows (box x) r) (bit : Single 1 (allBit d K) q) (site : Arena d)
    (pay : q^r*p ≤ L) (few : ∀ j < k, ¬ Capped d K 1 B L y j) :
    TestedPair (box x) (box y) k p L := by
  classical
  change ∃ P : Arena d → A → Prop, (∀ a, x a ≠ 0 → ∀ i, P i (a i)) ∧
    ∃ _ : Fintype {a : Arena d → A // ∀ i, P i (a i)},
      Fintype.card {a : Arena d → A // ∀ i, P i (a i)} ≤ 2^r at fit
  obtain ⟨P,support,fs,size⟩ := fit
  let u := fun i => trimPrefix P (f i)
  have total : (∑ i, u i) = tensor x y := trim_total sum P support
  have cost (i : Fin k) (v : Module.Dual K (Tensor (Arena d) A K)) :
      Within 1 (q^r*p) (prefixTest v (u i)) :=
    (w i).trim_test P bit site size v
  have test (v : Module.Dual K (Tensor (Arena d) A K)) (one : v x = 1) :
      Essential L (fun i => prefixTest v (u i)) := by
    apply essential_of_minimal _ (fun i => cost i v) pay few
    rw [← map_sum,total,prefixTest_tensor v x y one]
  suffices iso : Isolates u x by
    have span := prefix_in_span (f := u) (x := x) L test
    exact ⟨u,total,fun i => (w i).trim P,test,span,iso⟩
  by_contra bad
  obtain ⟨j,v,hj,eq⟩ := separate_probes total bad
  let g := fun i => prefixTest (v i) (u i)
  have gz : g j = 0 := by
    unfold g
    rw [hj]
    rfl
  have sub := within_sum (f := g) (fun i => cost i (v i)) pay (Finset.univ.erase j)
  apply few (Finset.univ.erase j).card (by
    simpa using Finset.card_erase_lt_of_mem (Finset.mem_univ j))
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ j),gz,sub_zero,show ∑ i, g i = y from eq] at sub
  exact sub

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
