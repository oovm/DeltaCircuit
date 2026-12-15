import DeltaCircuitAlgebraicComplexity.ValiantWireLayer

/-! A whole layer can be eliminated at once. The choice of weights
does not inspect any row coordinates belonging to later layers. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Peel
open Finset Slices
open scoped Classical

variable {K Q J I : Type} [Field K] [Fintype Q] [Fintype I]
  {S : Finset J} {P R : J → Prop} {j : J}
  {u v : (J → Q) → (J → Q) → K}

theorem run_congr (a : J → Q) (f : J → Q → K) (l : List J)
    (eq : ∀ x y : J → Q, (∀ k ∈ l, x k = a k) → u x y = v x y) :
    run a f l u = run a f l v := by
  induction l generalizing u v with
  | nil => exact funext fun x => funext fun y => eq x y (by simp)
  | cons k l ih =>
    rw [run,run]
    apply ih
    intro x y agree
    apply sum_congr rfl
    intro t _
    apply congrArg (f k t * ·)
    apply eq
    intro h mem
    by_cases ne : h = k
    · simp [ne]
    · simpa [ne] using agree h ((List.mem_cons.mp mem).resolve_left ne)

theorem run_zero (a : J → Q) (f : J → Q → K) (l : List J) :
    run a f l (fun _ _ => (0 : K)) = fun _ _ => 0 := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [run,show step k (a k) (f k) (fun _ _ => (0 : K)) = (fun _ _ => 0) by
      funext x y; simp [step]]
    exact ih

theorem run_kill (hv : Local S P R v) (off : ¬ R j)
    (a : J → Q) (f : J → Q → K) (l : List J) (mem : j ∈ l)
    (g : Q → K) (ker : ∑ t, f j t * g t = 0) :
    run a f l (fun x y => g (y j) * v x y) = fun _ _ => 0 := by
  induction l generalizing S v with
  | nil => simp at mem
  | cons k l ih =>
    rw [run]
    by_cases e : j = k
    · subst k
      have vanish : step j (a j) (f j) (fun x y => g (y j) * v x y) = fun _ _ => 0 := by
        funext x y
        trans (∑ t, f j t * g t) * v (Function.update x j (a j)) (Function.update y j (a j))
        · unfold step
          rw [sum_mul]
          apply sum_congr rfl
          intro t _
          simp only [Function.update_self]
          rw [hv.const off _ y (a j) t,mul_assoc]
        · rw [ker,zero_mul]
      rw [vanish,run_zero]
    · have pull : step k (a k) (f k) (fun x y => g (y j) * v x y) =
          fun x y => g (y j) * step k (a k) (f k) v x y := by
        funext x y
        unfold step
        rw [mul_sum]
        apply sum_congr rfl
        intro t _
        simp only [Function.update_of_ne e,mul_left_comm]
      rw [pull]
      exact ih (hv.sum k (a k) (f k)) ((List.mem_cons.mp mem).resolve_left e)

/-- In the active part of the list the chosen factor sees just its own column.
Its row coordinates may be in the same layer, except for its own address. -/
theorem eliminate (l : List J) (d : I → J) (U V : I → (J → Q) → (J → Q) → K)
    (A B : I → J → Prop)
    (hu : ∀ i, Local S (A i) (B i) (U i))
    (hv : ∀ i, Local S (fun _ => True) (fun k => ¬ B i k) (V i))
    (rows : ∀ i k, k ∈ S → A i k → k ≠ d i ∧ k ∈ l)
    (cols : ∀ i k, k ∈ S → B i k → k = d i)
    (seen : ∀ i, B i (d i)) (mem : ∀ i, d i ∈ l)
    (small : Fintype.card I < Fintype.card Q) [Fintype J] :
    ∃ (a : J → Q) (f : J → Q → K), (∀ k, f k (a k) = 1) ∧
      ∀ i, run a f l (fun x y => U i x y * V i x y) = fun _ _ => 0 := by
  let restore (j : J) (z : Rest J Q j) (t : Q) (k : J) :=
    if h : k = j then t else z ⟨k,h⟩
  let L (i : I) (z : Rest J Q (d i)) (t : Q) := U i (restore (d i) z t) (fun _ => t)
  obtain ⟨a,f,norm,ker⟩ := escape d L small
  refine ⟨a,f,norm,fun i => ?_⟩
  let g := L i (away (d i) a)
  refine Eq.trans ?_ (run_kill (hv i) (not_not.mpr (seen i)) a f l (mem i) g (ker i))
  apply run_congr
  intro x y eq
  apply congrArg (· * V i x y)
  unfold g L
  apply hu i
  · intro k hk h
    obtain ⟨ne,inside⟩ := rows i k hk h
    simpa [restore,away,ne] using eq k inside
  · intro k hk h
    exact congrArg y (cols i k hk h)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Peel
