import DeltaCircuitAlgebraicComplexity.ValiantGridNullMatrices

/-! A single local matrix can scale the matched rows and transform every
opposite row independently. Both operations are performed before mirroring. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K A : Type} [Field K] [Fintype A] {e : Fin d}
  {x : Tensor (Arena d) A K} {f : Fin k → Tensor (Arena d) A K}
  {p q B : ℝ} {read : A → Bool} {F : Arena d → A → A}

omit [Fintype A] in
theorem keep_one (e : Fin d) (read : A → Bool) (s b : Bool)
    (g : Tensor (Arena d) A K) (y : Arena d → A) :
    keepEnds e read {s} b g y = if read (y (tipAt e s)) = b then g y else 0 := by
  classical
  simp [keepEnds]

theorem legMap_mask (e : Fin d) (read : A → Bool) (s b : Bool)
    (g : Tensor (Arena d) A K) (M : A → A → K) :
    legMap (tipAt e s) (keepEnds e read {s} b g) M =
      legMap (tipAt e s) g (fun a y => if read a = b then M a y else 0) := by
  classical
  let L (_ : Arena d) (a y : A) : K := if a = y then 1 else 0
  funext y
  change action (keepEnds e read {s} b g) (Function.update L (tipAt e s) M) y =
    action g (Function.update L (tipAt e s) (fun a y => if read a = b then M a y else 0)) y
  rw [vary_action,vary_action]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [keep_one]
  split <;> simp

open scoped Classical in
theorem legMap_id (s : Arena d) (g : Tensor (Arena d) A K) :
    legMap s g (fun a y => if a = y then 1 else 0) = g := by
  let L (_ : Arena d) (a y : A) : K := if a = y then 1 else 0
  change action g (Function.update L s (L s)) = g
  rw [Function.update_eq_self]
  exact Idle.identity_action g

theorem combine_endpoint_rows (e : Fin d) (read : A → Bool) (s b : Bool)
    (g : Tensor (Arena d) A K) (t : K) (M : A → A → K) :
    Locally (box g) (box (t • keepEnds e read {s} b g +
      legMap (tipAt e s) (keepEnds e read {s} (!b) g) M)) := by
  classical
  let I (a y : A) : K := if a = y then 1 else 0
  have eq : keepEnds e read {s} b g =
      legMap (tipAt e s) g (fun a y => if read a = b then I a y else 0) :=
    (legMap_id (tipAt e s) (keepEnds e read {s} b g)).symm.trans (legMap_mask e read s b g I)
  rw [eq,legMap_mask,← map_smul,← map_add]
  exact ⟨_,rfl⟩

omit [Fintype A] in
theorem synced_rows (sync : ∀ y, x y ≠ 0 →
    read (y (tipAt e true)) = read (y (tipAt e false))) (s b : Bool) :
    keepEnds e read {s} b (keepEnds e read {!s} b x) = keepEnds e read {s} b x ∧
    keepEnds e read {s} (!b) (keepEnds e read {!s} b x) = 0 := by
  constructor <;> funext y <;>
    rw [keep_one,keepEnds_sync sync _ (Finset.singleton_nonempty _) b y]
  · rw [keepEnds_sync sync _ (Finset.singleton_nonempty _) b y]
    by_cases h : x y = 0
    · simp [h]
    cases s <;> simp [sync y h] <;> grind
  · by_cases h : x y = 0
    · simp [h]
    cases s <;> cases b <;> simp [sync y h] <;> cases read (y (tipAt e false)) <;> simp

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
