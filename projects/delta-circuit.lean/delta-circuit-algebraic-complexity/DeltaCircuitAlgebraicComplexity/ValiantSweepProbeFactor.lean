import DeltaCircuitAlgebraicComplexity.ValiantSweepBoxDirections

/-! Recover a factor from a partially prescribed product. Two probes
with different labels suffice. If neither is available, every nonzero
column has the very same set of prescribed rows. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {X B Q K : Type} [Field K] {d s : ℕ} {c : Side}

def Readable (c : Side) (s : ℕ) (f : Ports Q d → K) :=
  ∃ r, r ≤ s ∧ Separated (cutTable c f) r

theorem read_scale {f : Ports Q d → K} (h : Readable c s f) (a : K) :
    Readable c s (fun z => f z * a) := by
  obtain ⟨r,le,cost⟩ := h
  have one := Separated.single (fun _ : Ports Q d => a) (fun _ : Ports Q d => (1 : K))
  have prod := cost.mul one
  simp only [mul_one] at prod
  exact ⟨r,le,prod⟩

theorem read_switch {f g : Ports Q d → K} {p : Ports Q d → Prop}
    (mask : Separated (cutTable c (fun z => if p z then (1 : K) else 0)) 1)
    (left : Readable c s f) (right : Readable c s g) :
    Readable c (s+(s+s)) (fun z => if p z then f z else g z) := by
  obtain ⟨r,lr,cr⟩ := left
  obtain ⟨t,lt,ct⟩ := right
  have neg := (Separated.single (fun _ : Ports Q d => (-1 : K)) (fun _ : Ports Q d => (1 : K))).mul ct
  rw [one_mul] at neg
  have cost := ct.add (mask.mul (cr.add neg))
  rw [one_mul] at cost
  refine ⟨_,Nat.add_le_add lt (Nat.add_le_add lr lt),?_⟩
  convert cost using 1
  funext x y
  by_cases h : p (join c x y) <;> simp [cutTable,h]

variable {R : Ports Q d → X → Prop} {P : Ports Q d → B} {D : X → B}
  {U : Ports Q d → K} {V : X → K} {H : Ports Q d → X → K}

theorem probe_factor (miss : ∀ x y, ¬ R x y → P x = D y)
    (glue : ∀ x y z w, ¬ R x y → ¬ R z w → D y = D w → ¬ R x w)
    (mask : ∀ b, Separated (cutTable c (fun z => if P z = b then (1 : K) else 0)) 1)
    (ok : ∀ x y, R x y → H x y = U x * V y)
    (cost : ∀ y, Readable c s (fun x => H x y)) {b : X} (vb : V b ≠ 0) :
    Readable c (s+(s+s)) U ∨
      ((∃ x, ¬ R x b) ∧ ∀ y, V y ≠ 0 → D y = D b ∧ ∀ x, R x y ↔ R x b) := by
  have recover (y) (vy : V y ≠ 0) (x) (good : R x y) : H x y * (V y)⁻¹ = U x := by
    rw [ok _ _ good,mul_assoc,mul_inv_cancel₀ vy,mul_one]
  by_cases free : ∃ y, V y ≠ 0 ∧ ∀ x, R x y
  · obtain ⟨y,vy,all⟩ := free
    obtain ⟨r,le,rep⟩ := read_scale (cost y) (V y)⁻¹
    have eq : U = fun x => H x y * (V y)⁻¹ := funext fun x => (recover y vy x (all x)).symm
    rw [eq]
    exact .inl ⟨r,by omega,rep⟩
  have hole (y) (vy : V y ≠ 0) : ∃ x, ¬ R x y :=
    not_forall.mp fun h => free ⟨y,vy,h⟩
  by_cases diff : ∃ y, V y ≠ 0 ∧ D y ≠ D b
  · obtain ⟨y,vy,ne⟩ := diff
    have eq : U = fun x => if P x = D b then H x y * (V y)⁻¹ else H x b * (V b)⁻¹ := by
      funext x
      split
      next hx => exact (recover y vy x (by
        by_contra bad
        exact ne ((miss x y bad).symm.trans hx))).symm
      next hx => exact (recover b vb x (Classical.byContradiction fun bad => hx (miss x b bad))).symm
    rw [eq]
    exact .inl (read_switch (mask _) (read_scale (cost y) _) (read_scale (cost b) _))
  refine .inr ⟨hole b vb,fun y vy => ?_⟩
  have eq : D y = D b := Classical.byContradiction fun ne => diff ⟨y,vy,ne⟩
  obtain ⟨z,hz⟩ := hole y vy
  obtain ⟨w,hw⟩ := hole b vb
  exact ⟨eq,fun x => ⟨fun h => Classical.byContradiction fun bad => glue x b z y bad hz eq.symm h,
    fun h => Classical.byContradiction fun bad => glue x y w b bad hw eq h⟩⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
