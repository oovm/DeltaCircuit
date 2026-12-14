import DeltaCircuitAlgebraicComplexity.ValiantLayerProgram

/-!
The same alternating table works for all orders. Each transition in a
fixed state sequence sees only one of the two input words.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.LayerProgram
open MvPolynomial Finset Address

variable {K R : Type} [Field K] {n : ℕ}

abbrev Slot (n : ℕ) := Option (Fin (n+1))

/-- A sender may use one scalar per component of the decomposition. -/
def Split {X : Type} (M : X → X → K) (N : ℕ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (f g : B → X → K),
    Fintype.card B ≤ N ∧ ∀ x y, M x y = ∑ i, f i x * g i y

theorem split_sum {A X : Type} [Fintype A] {N : ℕ}
    (M : A → X → X → K) (h : ∀ i, Split (M i) N) :
    Split (fun x y => ∑ i, M i x y) (Fintype.card A * N) := by
  classical
  choose B inst f g size value using h
  let _ : ∀ i, Fintype (B i) := inst
  refine ⟨Σ i, B i, inferInstance, (fun z => f z.1 z.2), (fun z => g z.1 z.2), ?_, ?_⟩
  · rw [Fintype.card_sigma]
    exact (sum_le_sum fun i _ => size i).trans (by simp)
  · intro x y
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => value i x y

theorem split_slot {M : Index n → Index n → K} {N : ℕ} (s : Split M N)
    (i : Slot n) (f : Fin (n+1) × Fin (n+1) → K) :
    Split (fun x y => f (edges x y i) * M x y) N := by
  obtain ⟨B,inst,u,v,c,e⟩ := s
  let z : Index n := fun _ => 0
  rcases side i with l | r
  · refine ⟨B,inst,fun j x => f (edges x z i) * u j x,v,c,fun x y => ?_⟩
    dsimp only
    rw [l x y z,e,mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc ..).symm
  · refine ⟨B,inst,u,fun j y => f (edges z y i) * v j y,c,fun x y => ?_⟩
    dsimp only
    rw [r x y z,e,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem powers_perm {σ : Type} {l r : List σ} (h : l.Perm r) :
    Mixed.powers l = Mixed.powers r := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [Mixed.powers,ih]
  | swap => simp only [Mixed.powers]; ac_rfl
  | trans _ _ a b => exact a.trans b

variable [Fintype R] [DecidableEq R]

theorem split_response (w : Labels (Slot n) (Fin (n+1)) R K) (l : List (Slot n))
    (nd : l.Nodup) (a b : R) :
    Split (fun x y => response w l a b (edges x y)) (Fintype.card R ^ l.length) := by
  induction l generalizing b with
  | nil =>
    refine ⟨Unit,inferInstance,fun _ _ => (run w [] a b).coeff 0,fun _ _ => 1,
      by simp,fun x y => ?_⟩
    simp [response,Mixed.powers]
  | cons i l ih =>
    rw [List.length_cons,pow_succ']
    simp_rw [peel w i l nd]
    apply split_sum
    intro j
    exact split_slot (ih (List.nodup_cons.mp nd).2 j) i (w.weight (i,j,b))

/-- Work with any permutation of the original variable blocks. -/
theorem transfer (w : Labels (Slot n) (Fin (n+1)) R K) (l : List (Slot n))
    (ord : l.Perm (slots n)) (a b : R) :
    Split (fun x y => table (run w l a b) x y) (Fintype.card R ^ (n+2)) := by
  have h := split_response w l (ord.nodup_iff.mpr (slots_nodup n)) a b
  have size : l.length = n+2 := ord.length_eq.trans (by simp [slots])
  rw [size] at h
  have eq : (fun x y => table (run w l a b) x y) =
      (fun x y => response w l a b (edges x y)) := by
    funext x y
    rw [table,Matrix.of_apply,addr,response,powers_perm (ord.map _)]
  rw [eq]
  exact h

theorem split_channels {M : Tables K} {r : ℕ} {u : ℕ → ℕ} (hu : Bounded u)
    (ok : ∀ n, Split (fun x y => M n x y) (u n * r^(n+1))) : M ∈ Channels K r := by
  refine ⟨u,hu,fun n => ?_⟩
  obtain ⟨B,inst,f,g,c,e⟩ := ok n
  let P : Protocol B Unit (Index n) K := ⟨fun _ _ => (), f, fun j _ => g j⟩
  exact ⟨B,Unit,inst,inferInstance,P,by simpa using c,Matrix.ext fun x y => e x y⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.LayerProgram
