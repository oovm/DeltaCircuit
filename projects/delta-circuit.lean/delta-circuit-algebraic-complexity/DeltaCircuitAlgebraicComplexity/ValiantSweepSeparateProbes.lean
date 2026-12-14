import DeltaCircuitAlgebraicComplexity.ValiantSweepDoubleFill

/-! Recursive readings give independent completions of horizontal
and vertical slices. Only a prescribed pivot has to be shared. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {B Q K : Type} [Field K] {d s q : ℕ} {c : Side}
  {R : Ports Q d → Ports Q d → Prop} {P D : Ports Q d → B}
  {U V : Ports Q d → K} {H M : Ports Q d → Ports Q d → K} {b : Ports Q d}

theorem splice_exception
    (glue : ∀ x y z w, ¬ R x y → ¬ R z w → D y = D w → ¬ R x w)
    (mask : ∀ t, Separated (cutTable c (fun z => if D z = t then (1 : K) else 0)) 1)
    (h : ∀ x y, R x y → H x y = U x * V y)
    (m : ∀ x y, R x y → M x y = U x * V y)
    (row : Readable c s (fun x => H x b)) (col : Readable c q (M b))
    (good : R b b) (ub : U b ≠ 0) (vb : V b ≠ 0)
    (stuck : (∃ x, ¬ R x b) ∧ ∀ y, V y ≠ 0 → D y = D b ∧ ∀ x, R x y ↔ R x b) :
    ∃ f, Readable c (branchBudget s q) f ∧ ∀ x, R x x → f x = U x * V x := by
  let F := fun x y => if y = b then H x y else M x y
  have agree (x y) (hit : R x y) : F x y = U x * V y := by simp [F,h x y hit,m x y hit]
  have eq : F b = M b := by
    funext y
    by_cases hy : y = b
    · subst y
      simp [F,h b b good,m b b good]
    simp [F,hy]
  apply probe_exception glue mask agree _ _ good ub vb stuck
  · simpa [F] using row
  · rw [eq]; exact col

theorem separate_probes
    (miss : ∀ x y, ¬ R x y → P x = D y)
    (glue : ∀ x y z w, ¬ R x y → ¬ R z w → D y = D w → ¬ R x w)
    (left : ∀ t, Separated (cutTable c (fun z => if P z = t then (1 : K) else 0)) 1)
    (right : ∀ t, Separated (cutTable c (fun z => if D z = t then (1 : K) else 0)) 1)
    (h : ∀ x y, R x y → H x y = U x * V y)
    (m : ∀ x y, R x y → M x y = U x * V y)
    (rows : ∀ y, Readable c s (fun x => H x y)) (cols : ∀ x, Readable c q (M x))
    (good : R b b) (ub : U b ≠ 0) (vb : V b ≠ 0) :
    ∃ f, Readable c (branchBudget s q) f ∧ ∀ x, R x x → f x = U x * V x := by
  rcases probe_factor miss glue left h rows vb with u | stuck
  · have opp (x y) (bad : ¬ R y x) := (miss y x bad).symm
    have cross (x y z w) (bad : ¬ R y x) (k : ¬ R w z) (eq : P y = P w) : ¬ R w x :=
      glue w z y x k bad ((miss w z k).symm.trans (eq.symm.trans (miss y x bad)))
    have mv (x y) (hit : R y x) : M y x = V x * U y := (m y x hit).trans (mul_comm _ _)
    rcases probe_factor (R := flip R) (H := flip M) opp cross right mv cols ub with v | stuck
    · exact ⟨_,read_product u v,fun _ _ => rfl⟩
    have hv (x y) (hit : R y x) : H y x = V x * U y := (h y x hit).trans (mul_comm _ _)
    obtain ⟨f,low,eq⟩ := splice_exception (R := flip R) (H := flip M) (M := flip H)
      cross left mv hv (cols b) (rows b) good vb ub stuck
    rw [show branchBudget q s = branchBudget s q from Nat.mul_comm _ _] at low
    exact ⟨f,low,fun x hit => (eq x hit).trans (mul_comm _ _)⟩
  exact splice_exception glue right h m (rows b) (cols b) good ub vb stuck

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
