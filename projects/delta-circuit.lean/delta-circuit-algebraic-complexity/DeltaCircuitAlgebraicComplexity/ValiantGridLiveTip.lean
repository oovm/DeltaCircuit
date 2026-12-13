import DeltaCircuitAlgebraicComplexity.ValiantGridCommonSurvivor

/-! Pin inactive sites to a common letter. Isolating one live endpoint
now permits arbitrary placement of internal sites and previously erased wires. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K A : Type} [Field K] [Fintype A] {z : Format (Arena d) K}
  {s : Finset (Fin d)} {i : Fin d} {h : Arena d → ℝ} {t : ℝ}

def liveEnd (s : Finset (Fin d)) : Arena d → Prop
  | .inl _ => False
  | .inr (e,_) => e ∈ s

open scoped Classical in
def freezeSites (s : Finset (Fin d)) (b : A) (p : Arena d) (a : A) : A :=
  if liveEnd s p then a else b

def LoneTip (s : Finset (Fin d)) (i : Fin d) (h : Arena d → ℝ) (t : ℝ) : Prop :=
  ∀ p, liveEnd s p → (h p < t ↔ p = tipAt i true)

omit [Fintype A] in
theorem freeze_target (K : Type) [Field K] (s : Finset (Fin d)) (b : A) :
    evaluateAt (freezeSites s b) (wordTarget K A s) = wordTarget K A s := by
  classical
  funext y
  have ok (e : Fin d) (he : e ∈ s) (p : Bool) :
      freezeSites s b (tipAt e p) (y (tipAt e p)) = y (tipAt e p) := by
    simp [freezeSites,liveEnd,tipAt,he]
  simp only [evaluateAt,wordTarget]
  congr 1
  exact propext (forall_congr' fun e => forall_congr' fun he => by rw [ok e he,ok e he])

theorem LoneTip.rank (one : LoneTip s i h t) (b : A) {f : Tensor (Arena d) A K}
    (loc : Locally z (box f)) :
    levelRank (isolateTip i) 1 (box (evaluateAt (freezeSites s b) f)) ≤ levelRank h t z := by
  classical
  let : Nonempty A := ⟨b⟩
  let e := Equiv.sumCompl fun p => isolateTip i p < 1
  let w := fun (x : {p // isolateTip i p < 1} → A) (y : {p // ¬isolateTip i p < 1} → A)
    (p : Arena d) => freezeSites s b p (Cut.join e x y p)
  have rel (p) (mem : liveEnd s p) : h p < t ↔ isolateTip i p < 1 := by
    rw [one p mem]
    by_cases eq : p = tipAt i true <;> simp [isolateTip,eq]
  apply read_rank (y := box f) (f := f) loc h t w
  · intro x y y' p hp
    by_cases mem : liveEnd s p
    · have eq : e (.inl ⟨p,(rel p mem).mp hp⟩) = p := rfl
      unfold w
      generalize ha : (⟨p,(rel p mem).mp hp⟩ : {p // isolateTip i p < 1}) = a at eq
      rw [← eq,Cut.join,Cut.join,Equiv.symm_apply_apply]
      rfl
    · simp [w,freezeSites,mem]; rfl
  · intro x x' y p hp
    by_cases mem : liveEnd s p
    · have eq : e (.inr ⟨p,mt (rel p mem).mpr hp⟩) = p := rfl
      unfold w
      generalize ha : (⟨p,mt (rel p mem).mpr hp⟩ : {p // ¬isolateTip i p < 1}) = a at eq
      rw [← eq,Cut.join,Cut.join,Equiv.symm_apply_apply]
      rfl
    · simp [w,freezeSites,mem]; rfl

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
