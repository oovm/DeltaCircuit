import DeltaCircuitAlgebraicComplexity.ValiantSweepProbeFactor

/-! The single-label exception only leaves probe errors where the
other factor vanishes, or where the diagonal value is not prescribed. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {B Q K : Type} [Field K] {d s : ℕ} {c : Side}
  {R : Ports Q d → Ports Q d → Prop} {P D : Ports Q d → B}
  {U V : Ports Q d → K} {H : Ports Q d → Ports Q d → K} {b : Ports Q d}

def branchBudget (s t : ℕ) := (s+(s+s)) * (t+(t+t))

def probeBudget (s : ℕ) := (s+(s+s)) * (s+(s+s))

theorem read_product {t : ℕ} (left : Readable c s U) (right : Readable c t V) :
    Readable c (s*t) (fun z => U z * V z) := by
  obtain ⟨r,lr,cr⟩ := left
  obtain ⟨u,lu,cu⟩ := right
  exact ⟨_,Nat.mul_le_mul lr lu,cr.mul cu⟩

theorem probe_exception {q : ℕ}
    (glue : ∀ x y z w, ¬ R x y → ¬ R z w → D y = D w → ¬ R x w)
    (mask : ∀ t, Separated (cutTable c (fun z => if D z = t then (1 : K) else 0)) 1)
    (ok : ∀ x y, R x y → H x y = U x * V y)
    (row : Readable c s (fun x => H x b)) (col : Readable c q (H b))
    (good : R b b) (ub : U b ≠ 0) (vb : V b ≠ 0)
    (stuck : (∃ x, ¬ R x b) ∧ ∀ y, V y ≠ 0 → D y = D b ∧ ∀ x, R x y ↔ R x b) :
    ∃ f, Readable c (branchBudget s q) f ∧ ∀ x, R x x → f x = U x * V x := by
  obtain ⟨⟨z,hz⟩,all⟩ := stuck
  have recover : V = fun x => (if D x = D b then (1 : K) else 0) * (H b x * (U b)⁻¹) := by
    funext x
    by_cases same : D x = D b
    · have hit : R b x := Classical.byContradiction fun bad => glue b x z b bad hz same good
      rw [ite_eq_left same,one_mul,ok _ _ hit,mul_comm (U b),mul_assoc,mul_inv_cancel₀ ub,mul_one]
    · have vanish : V x = 0 := Classical.byContradiction fun ne => same (all x ne).1
      rw [ite_eq_right same,zero_mul,vanish]
  have right : Readable c q V := by
    rw [recover]
    have m : Readable c 1 (fun x => if D x = D b then (1 : K) else 0) := ⟨1,le_rfl,mask _⟩
    simpa only [one_mul] using read_product m (read_scale col (U b)⁻¹)
  obtain ⟨k,le,rep⟩ := read_product (read_scale row (V b)⁻¹) right
  refine ⟨_,⟨k,le.trans (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)),rep⟩,?_⟩
  intro x rx
  by_cases vx : V x = 0
  · simp [vx]
  have xb := ((all x vx).2 x).mp rx
  rw [ok _ _ xb,mul_assoc (U x),mul_inv_cancel₀ vb,mul_one]

theorem probe_product
    (miss : ∀ x y, ¬ R x y → P x = D y)
    (glue : ∀ x y z w, ¬ R x y → ¬ R z w → D y = D w → ¬ R x w)
    (left : ∀ t, Separated (cutTable c (fun z => if P z = t then (1 : K) else 0)) 1)
    (right : ∀ t, Separated (cutTable c (fun z => if D z = t then (1 : K) else 0)) 1)
    (ok : ∀ x y, R x y → H x y = U x * V y)
    (rows : ∀ y, Readable c s (fun x => H x y)) (cols : ∀ x, Readable c s (H x))
    (good : R b b) (ub : U b ≠ 0) (vb : V b ≠ 0) :
    ∃ f, Readable c (probeBudget s) f ∧ ∀ x, R x x → f x = U x * V x := by
  rcases probe_factor miss glue left ok rows vb with u | stuck
  · have opp (x y) (h : ¬ R y x) := (miss y x h).symm
    have cross (x y z w) (h : ¬ R y x) (k : ¬ R w z) (eq : P y = P w) : ¬ R w x :=
      glue w z y x k h ((miss w z k).symm.trans (eq.symm.trans (miss y x h)))
    have val (x y) (h : R y x) : H y x = V x * U y := (ok y x h).trans (mul_comm _ _)
    rcases probe_factor (R := flip R) (H := flip H) opp cross right val cols ub with v | stuck
    · exact ⟨_,read_product u v,fun _ _ => rfl⟩
    obtain ⟨f,low,eq⟩ := probe_exception (R := flip R) (H := flip H) cross left val
      (cols b) (rows b) good vb ub stuck
    exact ⟨f,low,fun x h => (eq x h).trans (mul_comm _ _)⟩
  exact probe_exception glue right ok (rows b) (cols b) good ub vb stuck

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
