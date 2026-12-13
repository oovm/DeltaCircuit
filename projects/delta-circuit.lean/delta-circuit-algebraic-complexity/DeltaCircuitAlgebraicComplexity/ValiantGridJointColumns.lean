import DeltaCircuitAlgebraicComplexity.ValiantGridPrefixTest

/-! One joint suffix functional isolates any prescribed summand. If the
required vector is outside the joint column span, a separating functional
produces different tests for different summands and deletes one of them. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k r : ℕ} {K A B : Type} [Field K] [Fintype A] [Fintype B]
  {p q L : ℝ} {f : Fin k → Tensor (Arena d) (A × B) K}

def jointColumn (f : Fin k → Tensor (Arena d) (A × B) K) (b : Arena d → B)
    (i : Fin k) := columnAt (f i) b

def Isolates (f : Fin k → Tensor (Arena d) (A × B) K) (x : Tensor (Arena d) A K) :=
  ∀ j, Pi.single j x ∈ Submodule.span K (Set.range (jointColumn f))

omit [Fintype A] [Fintype B] in
theorem joint_column_total {x : Tensor (Arena d) A K} {y : Tensor (Arena d) B K}
    (sum : (∑ i, f i) = tensor x y) (b : Arena d → B) :
    (∑ i, jointColumn f b i) = y b • x := by
  funext a
  have eq := congrFun sum (fun i => (a i,b i))
  rw [Finset.sum_apply] at eq ⊢
  exact eq.trans (mul_comm _ _)

omit [Fintype A] [Fintype B] in
theorem separate_probes {x : Tensor (Arena d) A K} {y : Tensor (Arena d) B K}
    (sum : (∑ i, f i) = tensor x y) (bad : ¬ Isolates f x) :
    ∃ (j : Fin k) (v : Fin k → Module.Dual K (Tensor (Arena d) A K)),
      v j = 0 ∧ (∑ i, prefixTest (v i) (f i)) = y := by
  classical
  unfold Isolates at bad
  push Not at bad
  obtain ⟨j,out⟩ := bad
  obtain ⟨u,ne,kill⟩ := Submodule.exists_le_ker_of_notMem out
  let w : Module.Dual K (Fin k → Tensor (Arena d) A K) := (u (Pi.single j x))⁻¹ • u
  let e (i : Fin k) : Tensor (Arena d) A K →ₗ[K] (Fin k → Tensor (Arena d) A K) :=
    LinearMap.single K (fun _ => Tensor (Arena d) A K) i
  have one : w (e j x) = 1 := by
    change (u (Pi.single j x))⁻¹ * u (Pi.single j x) = 1
    exact inv_mul_cancel₀ ne
  refine ⟨j,fun i => w.comp (e j - e i),by simp,?_⟩
  funext b
  have zero : w (jointColumn f b) = 0 := by
    have eq : u (jointColumn f b) = 0 :=
      LinearMap.mem_ker.mp (kill (Submodule.subset_span (Set.mem_range_self b)))
    simp [w,eq]
  have diag : (∑ i, e i (jointColumn f b i)) = jointColumn f b := by
    funext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i (jointColumn f b)
  rw [Finset.sum_apply]
  change (∑ i, w (e j (jointColumn f b i) - e i (jointColumn f b i))) = _
  rw [← map_sum,Finset.sum_sub_distrib,diag,← map_sum,joint_column_total sum,map_sub,zero,
    sub_zero,map_smul,map_smul,one,smul_eq_mul,mul_one]

theorem joint_isolation {x : Tensor (Arena d) A K} {y : Tensor (Arena d) B K}
    (sum : (∑ i, f i) = tensor x y) (within : ∀ i, Within 1 p (f i))
    (bit : Single 1 (allBit d K) q) (site : Arena d)
    (count : Fintype.card (Arena d → A) ≤ 2^r) (pay : q^r*p ≤ L)
    (few : ∀ j < k, ¬ Capped d K 1 B L y j) : Isolates f x := by
  classical
  by_contra bad
  obtain ⟨j,v,hj,eq⟩ := separate_probes sum bad
  let g := fun i => prefixTest (v i) (f i)
  have gz : g j = 0 := by
    unfold g
    rw [hj]
    rfl
  have sub := within_sum (f := g) (fun i => (within i).prefixTest bit site count (v i))
    pay (Finset.univ.erase j)
  apply few (Finset.univ.erase j).card (by
    simpa using Finset.card_erase_lt_of_mem (Finset.mem_univ j))
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ j),gz,sub_zero,show ∑ i, g i = y from eq] at sub
  exact sub

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
