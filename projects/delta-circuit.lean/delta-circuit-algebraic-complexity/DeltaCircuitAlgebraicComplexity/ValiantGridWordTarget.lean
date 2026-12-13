import DeltaCircuitAlgebraicComplexity.ValiantGridLocalSlices

/-! Read all live axes at once. Each endpoint carries a word of N bits;
local selection recovers the simultaneous equality tensor on these words. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K]

open scoped Classical in
def wordTarget (K : Type) [Field K] (A : Type) (s : Finset (Fin d)) : Tensor (Arena d) A K :=
  fun y => if ∀ e ∈ s, y (tipAt e true) = y (tipAt e false) then 1 else 0

theorem word_layer (K : Type) [Field K] (l : List (Fin d)) :
    ∃ u : Arena d → Bool → (block K l).alphabet,
      evaluateAt u (block K l).data = wordTarget K Bool l.toFinset := by
  classical
  induction l with
  | nil =>
    refine ⟨fun _ _ => (),?_⟩
    funext y
    simp only [List.toFinset_nil,wordTarget,Finset.notMem_empty,false_implies,
      implies_true,↓reduceIte]
    rfl
  | cons e l ih =>
    obtain ⟨v,eq⟩ := ih
    let u (s : Arena d) (a : Bool) := readLine e true a a s
    refine ⟨fun s a => (u s a,v s a),?_⟩
    funext y
    have line : (fun s => u s (y s)) = readLine e true (y (tipAt e true)) (y (tipAt e false)) := by
      funext s
      simp only [u,readLine,Bool.not_true]
      split_ifs <;> grind
    have ev : (demand K e).data (readLine e true (y (tipAt e true)) (y (tipAt e false))) =
        if y (tipAt e true) = y (tipAt e false) then 1 else 0 :=
      (congrArg (fun M : Matrix Bool Bool K => M (y (tipAt e true)) (y (tipAt e false)))
        (sample_line K e true)).trans Matrix.one_apply
    change (demand K e).data (fun s => u s (y s)) * evaluateAt v (block K l).data y = _
    rw [line,ev,eq]
    simp only [wordTarget,List.toFinset_cons,Finset.forall_mem_insert]
    split_ifs <;> simp_all

theorem word_power (K : Type) [Field K] (d N : ℕ) :
    ∃ (A : Type) (_ : Fintype A) (u : Arena d → A → (copies (fullBlock d K) N).alphabet),
      Fintype.card A = 2^N ∧
      evaluateAt u (copies (fullBlock d K) N).data = wordTarget K A Finset.univ := by
  classical
  induction N with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ _ => (),by simp,?_⟩
    funext y
    rw [wordTarget,ite_eq_left (by intros; exact Subsingleton.elim _ _)]
    rfl
  | succ N ih =>
    obtain ⟨A,fa,v,card,eq⟩ := ih
    obtain ⟨u,bit⟩ := word_layer K (List.finRange d)
    have all : (List.finRange d).toFinset = Finset.univ := by ext; simp
    rw [all] at bit
    refine ⟨Bool × A,inferInstance,fun s x => (u s x.1,v s x.2),?_,?_⟩
    · rw [Fintype.card_prod,Fintype.card_bool,card,pow_succ']
    funext y
    change evaluateAt u (block K (List.finRange d)).data (fun s => (y s).1) *
      evaluateAt v (copies (fullBlock d K) N).data (fun s => (y s).2) = _
    rw [bit,eq]
    simp only [wordTarget,Prod.ext_iff,forall_and,Finset.mem_univ,true_implies]
    split_ifs <;> simp_all

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
