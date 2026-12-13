import DeltaCircuitAlgebraicComplexity.ValiantGridDecoderSpace
import DeltaCircuit.ResidualSamples

/-! Pool one free correction per surviving branch. If a missing branch can
be synthesized modulo this pool, only its residual samples need selectors. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open JointResponse
variable {d k r : ℕ} {K A J : Type} [Field K] [Fintype A] [Fintype J]
  {p q B : ℝ} {f : Fin k → Tensor (Arena d) A K} {i j : Fin k}
  {z : Fin k → Format (Arena d) K}

def repairSpace (W : Fin k → Submodule K (Tensor (Arena d) A K))
    (s : Finset (Fin k)) : Submodule K (Tensor (Arena d) A K) where
  carrier := {x | ∃ g : Fin k → Tensor (Arena d) A K, (∀ a, g a ∈ W a) ∧ ∑ a ∈ s, g a = x}
  zero_mem' := ⟨fun _ => 0,fun a => (W a).zero_mem,Finset.sum_const_zero⟩
  add_mem' := by
    rintro _ _ ⟨g,h,rfl⟩ ⟨g',h',rfl⟩
    exact ⟨fun a => g a + g' a,fun a => (W a).add_mem (h a) (h' a),Finset.sum_add_distrib⟩
  smul_mem' := by
    rintro c _ ⟨g,h,rfl⟩
    exact ⟨fun a => c • g a,fun a => (W a).smul_mem c (h a),(Finset.smul_sum ..).symm⟩

theorem single_plus_samples {u : Format (Arena d) K} {x : Tensor (Arena d) A K}
    (buy : Single 1 u p) (bit : Single 1 (allBit d K) q) (base : Locally u (box x))
    (v : J → Tensor (Arena d) A K) (maps : ∀ a, Locally u (box (v a)))
    (count : Fintype.card J + 1 ≤ 2^r) :
    Single 1 (box (x + ∑ a, v a)) (q^r*p) := by
  let t : Option J → Tensor (Arena d) A K := fun a => Option.elim a x v
  have eq : x + ∑ a, v a = ∑ a, t a := (Fintype.sum_option t).symm
  let e := (Fintype.equivFin (Option J)).symm
  rw [eq,← Equiv.sum_comp e t]
  apply buy.select_indices bit (by rw [Fintype.card_option]; exact count) (t ∘ e)
  intro a
  change Locally u (box (t (e a)))
  cases e a with
  | none => exact base
  | some b => exact maps b

theorem Essential.residual_lower (ess : Essential B f) (ne : i ≠ j)
    (bit : Single 1 (allBit d K) q) (buy : ∀ a, ∃ t, Single 1 (z a) t ∧ t ≤ p)
    (cap : p ≤ B) (pay : q^r*p ≤ B)
    (W : Fin k → Submodule K (Tensor (Arena d) A K))
    (free : ∀ a, FreeSpace (z a) (W a)) (base : ∀ a, f a ∈ W a)
    (v : J → Tensor (Arena d) A K) (maps : ∀ a, Locally (z i) (box (v a)))
    (modulo : f j - ∑ a, v a ∈ repairSpace W (Finset.univ.erase j)) :
    2^r ≤ residualRank (repairSpace W (Finset.univ.erase j)) v := by
  classical
  let s := Finset.univ.erase j
  let U := repairSpace W s
  by_contra! small
  obtain ⟨b,c,w,hw,eq⟩ := residual_sum U v
  let t := fun a => c a • v (b a)
  have diff : f j - ∑ a, t a ∈ U := by
    have h := U.add_mem modulo hw
    rw [eq] at h
    convert h using 1
    unfold t
    abel
  obtain ⟨g,hg,sum⟩ := diff
  let y := fun a => f a + g a + if a = i then ∑ a, t a else 0
  have within (a : Fin k) : Within 1 B (y a) := by
    obtain ⟨u,h,le⟩ := buy a
    have m := free a _ ((W a).add_mem (base a) (hg a))
    unfold y
    by_cases hit : a = i
    · subst a
      rw [ite_eq_left rfl]
      have h' := single_plus_samples h bit m t (fun b' => (maps _).scale _)
        (r := r) (by rw [Fintype.card_fin]; exact small)
      obtain ⟨l,lbuy,lm⟩ := h'
      exact ⟨l,_,lbuy,(mul_le_mul_of_nonneg_left le (pow_pos bit.pos r).le).trans pay,lm⟩
    · rw [ite_eq_right hit,add_zero]
      obtain ⟨l,lbuy,lm⟩ := h.image m
      exact ⟨l,_,lbuy,le.trans cap,lm⟩
  have rebuild := within_sum within le_rfl s
  have ins : i ∈ s := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
  have total : (∑ a ∈ s, y a) = ∑ a, f a := by
    unfold y
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left ins,sum]
    rw [show s = Finset.univ.erase j from rfl,Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    abel
  rw [total] at rebuild
  exact ess Finset.univ s.card (Finset.card_erase_lt_of_mem (Finset.mem_univ j)) rebuild

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
