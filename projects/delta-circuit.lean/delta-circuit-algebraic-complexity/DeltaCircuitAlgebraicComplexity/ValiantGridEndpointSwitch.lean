import DeltaCircuitAlgebraicComplexity.ValiantGridTargetTest

/-! A real bit on a demanded line can be read at either endpoint.
Toggling that bit at both ends preserves the entire target, including padding. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K] {e : Fin d} {z w : Format (Arena d) K}

def EndpointSwitch (e : Fin d) (z : Format (Arena d) K) : Prop :=
  ∃ (read : z.alphabet → Bool) (flip : Arena d → z.alphabet → z.alphabet),
    (∀ y, z.data y ≠ 0 → read (y (tipAt e true)) = read (y (tipAt e false))) ∧
    (∀ b a, read (flip (tipAt e b) a) = !(read a)) ∧
    (∀ s a, ¬ onLine e true s → flip s a = a) ∧
    evaluateAt flip z.data = z.data

theorem line_switch (K : Type) [Field K] (e : Fin d) : EndpointSwitch e (demand K e) := by
  classical
  let F (i : Arena d) (a : Bool) := if onLine e true i then !a else a
  let f := share false (onLine e true)
  have ends (b : Bool) : onLine e true (tipAt e b) := by cases b <;> simp [onLine]
  have inv (a : Bool) (y : Arena d → Bool) :
      f a = (fun i => F i (y i)) ↔ f (!a) = y := by
    rw [funext_iff,funext_iff]
    apply forall_congr'
    intro i
    by_cases h : onLine e true i
    · cases a <;> simp [F,f,share,h]
    · simp [F,f,share,h]
  refine ⟨id,F,?_,fun b a => ite_eq_left (ends b),fun _ _ h => ite_eq_right h,?_⟩
  · intro y hy
    rw [demand_array K e true] at hy
    obtain ⟨a,_,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have eq : f a = y := by
      by_contra h
      exact ne (ite_eq_right h)
    rw [← eq]
    simp [f,share,ends]
    rfl
  · funext y
    change (demand K e).data (fun i => F i (y i)) = (demand K e).data y
    rw [demand_array K e true]
    have eq (v : Arena d → Bool) : array K f (fun i => F i (v i)) = array K f v := by
      simp only [array,Fintype.sum_bool,inv true v,inv false v,Bool.not_true,Bool.not_false]
      by_cases ht : f true = v <;> by_cases hf : f false = v <;> simp [ht,hf]
    exact eq y

theorem EndpointSwitch.left (h : EndpointSwitch e z) (w : Format (Arena d) K) :
    EndpointSwitch e (z.pair w) := by
  obtain ⟨read,F,sync,toggle,idle,fix⟩ := h
  refine ⟨fun a => read a.1,fun i a => (F i a.1,a.2),?_,fun b a => toggle b a.1,?_,?_⟩
  · intro y ne
    exact sync (fun i => (y i).1) (left_ne_zero_of_mul ne)
  · intro i a h
    exact Prod.ext (idle i a.1 h) rfl
  · funext y
    exact congrArg (fun t => t * w.data (fun i => (y i).2))
      (congrFun fix (fun i => (y i).1))

theorem EndpointSwitch.right (h : EndpointSwitch e w) (z : Format (Arena d) K) :
    EndpointSwitch e (z.pair w) := by
  obtain ⟨read,F,sync,toggle,idle,fix⟩ := h
  refine ⟨fun a => read a.2,fun i a => (a.1,F i a.2),?_,fun b a => toggle b a.2,?_,?_⟩
  · intro y ne
    exact sync (fun i => (y i).2) (right_ne_zero_of_mul ne)
  · intro i a h
    exact Prod.ext rfl (idle i a.2 h)
  · funext y
    exact congrArg (fun t => z.data (fun i => (y i).1) * t)
      (congrFun fix (fun i => (y i).2))

theorem block_switch (K : Type) [Field K] (l : List (Fin d)) (h : e ∈ l) :
    EndpointSwitch e (block K l) := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · exact (line_switch K _).left _
    · exact (ih mem).right _

theorem power_switch (K : Type) [Field K] (e : Fin d) (n : ℕ) :
    EndpointSwitch e (copies (fullBlock d K) (n+1)) :=
  (block_switch K (List.finRange d) (e := e) (by simp)).left _

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
