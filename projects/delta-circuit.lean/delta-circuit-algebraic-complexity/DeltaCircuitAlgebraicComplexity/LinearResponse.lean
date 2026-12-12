import DeltaCircuitAlgebraicComplexity.LinearVolume

namespace DeltaCircuit.AlgebraicComplexity.LinearVolume

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A program can reread any earlier output. A step creates one new
function, with its coefficients fixed before the input is supplied. -/
abbrev Functions (ι : Type) := Set ((ι → ℂ) → ℂ)

def projections (ι : Type) : Functions ι := Set.range (fun i x => x i)

inductive GateStep : Functions ι → Nat → Functions ι → Prop where
  | combine {S : Functions ι} {f g : (ι → ℂ) → ℂ} {a b : ℂ} (hf : f ∈ S) (hg : g ∈ S)
      (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      GateStep S 1 (insert (fun x => a * f x + b * g x) S)

def Computes (F : (ι → ℂ) → (ι → ℂ)) (s : Nat) : Prop :=
  Budget.Achievable GateStep (projections ι) (fun S => ∀ i, (fun x => F x i) ∈ S) s

/-- The observation uses actual paired evaluations, including the base
value. Its linearity does not assume that the observed function is linear. -/
noncomputable def response (f : (ι → ℂ) → ℂ) : ι → ℂ :=
  fun j => f (Pi.single j 1) - f 0

theorem response_combine (a b : ℂ) (f g : (ι → ℂ) → ℂ) :
    response (fun x => a * f x + b * g x) = a • response f + b • response g := by
  funext j
  simp only [response, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem response_inputs : response '' projections ι = inputs ι := by
  have row (i : ι) : response (fun x => x i) = (1 : Matrix ι ι ℂ) i := by
    funext j
    simp [response, Pi.single_apply, Matrix.one_apply, eq_comm]
  ext u
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (row i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, row i⟩

theorem response_run {S : Functions ι} {s : Nat}
    (run : Budget.Run GateStep (projections ι) S s) :
    Budget.Run Step (inputs ι) (response '' S) s := by
  induction run with
  | initial => rw [response_inputs]; exact .initial
  | extend _ step ih =>
    cases step with
    | combine hf hg ha hb =>
      rw [Set.image_insert_eq, response_combine]
      exact .extend ih (.combine (Set.mem_image_of_mem _ hf) (Set.mem_image_of_mem _ hg) ha hb)

noncomputable def responseMatrix (F : (ι → ℂ) → (ι → ℂ)) : Matrix ι ι ℂ :=
  Matrix.of fun i => response (fun x => F x i)

/-- The determinant bound follows from extensional correctness, without
requiring coefficient vectors as part of a program or an output certificate. -/
theorem Computes.volume {F : (ι → ℂ) → (ι → ℂ)} {s : Nat} (h : Computes F s) :
    ‖(responseMatrix F).det‖ ≤ 2 ^ s := by
  obtain ⟨S, k, run, out, cost⟩ := h
  have bound := run_bound (response_run run) (responseMatrix F)
    (fun i => Set.mem_image_of_mem _ (out i))
  exact bound.trans (pow_le_pow_right₀ (by norm_num) cost)

end DeltaCircuit.AlgebraicComplexity.LinearVolume
