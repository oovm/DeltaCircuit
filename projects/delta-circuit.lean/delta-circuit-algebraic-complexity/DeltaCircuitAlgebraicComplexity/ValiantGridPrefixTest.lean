import DeltaCircuitAlgebraicComplexity.ValiantGridLocalFilter
import DeltaCircuitAlgebraicComplexity.ValiantGridLocalSlices

/-! A linear test on an entire prefix need not be local. Expand it in
coordinate probes and pay for the choice of probe once, at all sites. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k r : ℕ} {K A B : Type} [Field K] [Fintype A] [Fintype B]
  {p q L : ℝ} {f : Fin k → Tensor (Arena d) (A × B) K}

def columnAt (x : Tensor (Arena d) (A × B) K) (b : Arena d → B) : Tensor (Arena d) A K :=
  fun a => x (fun i => (a i,b i))

def prefixTest (v : Module.Dual K (Tensor (Arena d) A K)) :
    Tensor (Arena d) (A × B) K →+ Tensor (Arena d) B K where
  toFun x b := v (columnAt x b)
  map_zero' := funext fun _ => map_zero v
  map_add' _ _ := funext fun _ => map_add v _ _

omit [Fintype A] [Fintype B] in
theorem prefixTest_tensor (v : Module.Dual K (Tensor (Arena d) A K))
    (x : Tensor (Arena d) A K) (y : Tensor (Arena d) B K) (one : v x = 1) :
    prefixTest v (tensor x y) = y := by
  funext b
  have eq : columnAt (tensor x y) b = y b • x := by
    funext a
    exact mul_comm _ _
  change v (columnAt (tensor x y) b) = _
  rw [eq,map_smul,one,smul_eq_mul,mul_one]

theorem local_scaled_read (i : Arena d) (c : K) (u : Arena d → B → A)
    (x : Tensor (Arena d) A K) : Locally (box x) (box (c • evaluateAt u x)) := by
  classical
  refine ⟨fun j a b => (if a = u j b then 1 else 0) * (if j = i then c else 1),?_⟩
  funext b
  change (∑ a, x a * ∏ j, (if a j = u j (b j) then (1 : K) else 0) *
    (if j = i then c else 1)) = c * x (fun j => u j (b j))
  rw [Finset.sum_eq_single (fun j => u j (b j))]
  · simp [mul_comm]
  · intro a _ ne
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]),mul_zero]
  · simp

theorem Within.prefixTest {x : Tensor (Arena d) (A × B) K} (h : Within 1 p x)
    (bit : Single 1 (allBit d K) q) (site : Arena d)
    (count : Fintype.card (Arena d → A) ≤ 2^r)
    (v : Module.Dual K (Tensor (Arena d) A K)) :
    Within 1 (q^r*p) (Grid.prefixTest v x) := by
  classical
  obtain ⟨z,t,buy,le,loc⟩ := h
  have s : Single 1 (box x) t := ⟨z,buy,loc⟩
  let g (a : Arena d → A) := v (Pi.single a 1) • evaluateAt (fun j b => (a j,b)) x
  have eq : Grid.prefixTest v x = ∑ a, g a := by
    funext b
    have split : columnAt x b = ∑ a, columnAt x b a • Pi.single a (1 : K) := by
      funext a
      simp [Finset.sum_apply,Pi.single_apply]
    change v (columnAt x b) = _
    rw [split,map_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul]
    exact mul_comm _ _
  let e := (Fintype.equivFin (Arena d → A)).symm
  rw [eq,← Equiv.sum_comp e g]
  obtain ⟨y,b,m⟩ := s.select_indices bit count (g ∘ e)
    (fun j => local_scaled_read site _ _ x)
  exact ⟨y,_,b,mul_le_mul_of_nonneg_left le (pow_pos bit.pos r).le,m⟩

theorem essential_test {x : Tensor (Arena d) A K} {y : Tensor (Arena d) B K}
    (sum : (∑ i, f i) = tensor x y) (w : ∀ i, Within 1 p (f i))
    (bit : Single 1 (allBit d K) q) (site : Arena d)
    (count : Fintype.card (Arena d → A) ≤ 2^r) (pay : q^r*p ≤ L)
    (few : ∀ j < k, ¬ Capped d K 1 B L y j)
    (v : Module.Dual K (Tensor (Arena d) A K)) (one : v x = 1) :
    Essential L (fun i => prefixTest v (f i)) := by
  apply essential_of_minimal _ (fun i => (w i).prefixTest bit site count v) pay few
  rw [← map_sum,sum,prefixTest_tensor v x y one]

omit [Fintype A] in
theorem prefix_in_span {x : Tensor (Arena d) A K} (L : ℝ)
    (test : ∀ v : Module.Dual K (Tensor (Arena d) A K), v x = 1 →
      Essential L (fun i => prefixTest v (f i))) (s : Finset (Fin k)) (hs : s.Nonempty) :
    x ∈ Submodule.span K (Set.range (columnAt (∑ i ∈ s, f i))) := by
  by_contra out
  obtain ⟨v,ne,vanish⟩ := Submodule.exists_le_ker_of_notMem out
  let u : Module.Dual K (Tensor (Arena d) A K) := (v x)⁻¹ • v
  have one : u x = 1 := by simp [u,ne]
  apply (test u one).nonzero s hs
  rw [← map_sum]
  funext b
  have eq : v (columnAt (∑ i ∈ s, f i) b) = 0 :=
    LinearMap.mem_ker.mp (vanish (Submodule.subset_span (Set.mem_range_self b)))
  change u (columnAt (∑ i ∈ s, f i) b) = 0
  simp [u,eq]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
