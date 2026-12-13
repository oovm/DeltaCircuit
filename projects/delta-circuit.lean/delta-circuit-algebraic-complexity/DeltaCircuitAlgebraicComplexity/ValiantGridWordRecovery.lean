import DeltaCircuitAlgebraicComplexity.ValiantGridWordOrbit

/-! Read r copies on a single axis. Every word leaves at most 2^n
live letters, and summing its shifted slice restores the full tensor. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k n r : ℕ} {K A J : Type} [Field K] [Fintype A] [Fintype J]
  {e : Fin d} {z w : Format (Arena d) K}
  {x : Tensor (Arena d) A K} {f : Fin k → Tensor (Arena d) A K}
  {p q B : ℝ}

theorem power_word_orbit (K : Type) [Field K] (e : Fin d) (n r : ℕ) :
    let z := copies (fullBlock d K) (n+r)
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (read : z.alphabet → I)
      (F : I → Arena d → z.alphabet → z.alphabet),
      Fintype.card I = 2^r ∧ WordOrbit e z I read F ∧
      ∀ s b, ((letters z (tipAt e s)).filter fun a => read a = b).card ≤ 2^n := by
  induction r with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,fun _ => (),fun _ _ a => a,by simp,?_,?_⟩
    · exact ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ => ⟨(),rfl,fun _ _ => rfl⟩⟩
    · intro s b
      exact (Finset.card_filter_le _ _).trans (power_letters K n e s)
  | succ r ih =>
    let z := fullBlock d K
    let w := copies z (n+r)
    obtain ⟨I,fi,di,read,G,card,h,count⟩ := ih
    obtain ⟨head,F,sync,toggle,_,fix⟩ := block_switch K (List.finRange d) (e := e) (by simp)
    refine ⟨Bool × I,inferInstance,inferInstance,_,_,by simp [card,pow_succ'],
      h.prepend head F sync toggle fix,?_⟩
    intro s b
    have small : (letters z (tipAt e s)).card ≤ 2 :=
      (block_letters K (List.finRange d) e s).trans (by simp)
    exact (pair_word_count z w (tipAt e s) head read
      (fun _ ha _ hb => unique_live_letter head F fix (toggle s) small ha hb) b).trans (count s b.2)

def orbitSum (F : J → Arena d → A → A) : Module.End K (Tensor (Arena d) A K) where
  toFun g := ∑ j, evaluateAt (F j) g
  map_add' g h := by funext y; simp [Finset.sum_apply,evaluateAt,Finset.sum_add_distrib]
  map_smul' c g := by funext y; simp [Finset.sum_apply,evaluateAt,Finset.mul_sum]

theorem WordOrbit.recover [DecidableEq J] {read : z.alphabet → J}
    {F : J → Arena d → z.alphabet → z.alphabet} (h : WordOrbit e z J read F)
    (s : Bool) (b : J) :
    orbitSum F (keepEnds e (fun a => decide (read a = b)) {s} true z.data) = z.data := by
  classical
  funext y
  obtain ⟨j,hit,only⟩ := h.unique s (y (tipAt e s)) b
  change (∑ l, evaluateAt (F l)
    (keepEnds e (fun a => decide (read a = b)) {s} true z.data)) y = z.data y
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simpa only [evaluateAt,keep_one,decide_eq_true_eq,ite_eq_left hit] using
      congrFun (h.fix j) y
  · intro l _ ne
    have miss : read (F l (tipAt e s) (y (tipAt e s))) ≠ b := fun v => ne (only _ v)
    simp only [evaluateAt,keep_one,decide_eq_true_eq,ite_eq_right miss]
  · simp

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
