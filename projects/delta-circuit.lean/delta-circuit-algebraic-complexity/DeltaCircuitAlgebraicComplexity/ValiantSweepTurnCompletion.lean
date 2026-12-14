import DeltaCircuitAlgebraicComplexity.ValiantSweepProbePorts

/-! No rectangular support assumptions: a cheap completion of a sum
and a cheap transverse partner would complete the first atom itself. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {Q K : Type} [Field K] {d n t : ℕ} {c e : Side} {f g h : Ports Q d → K}

theorem turn_completion (a : Q) (one : Separated (cutTable e f) 1)
    (other : Separated (cutTable (turnCut c e) g) t)
    (agree : ∀ z, Off z → h z = (f + g) z) (low : Separated (cutTable c h) n) :
    ∃ u, Readable c (probeBudget (n+t)) u ∧ ∀ z, Off z → u z = f z := by
  have unit : Separated (1 : Ports Q d → Ports Q d → K) 1 := by
    change Separated (fun _ _ : Ports Q d => (1 : K)) 1
    simpa using Separated.single (fun _ : Ports Q d => (1 : K)) (fun _ : Ports Q d => (1 : K))
  have small : Separated (cutTable c (h - g) + 1 * cutTable c g) n := by
    rw [one_mul,show cutTable c (h - g) = cutTable c h - cutTable c g from rfl,sub_add_cancel]
    exact low
  have slices := transverse_slices (turned_recut other) unit small
  have same (b : Ports Q d) : join c b b = b := by ext i <;> simp [join]
  apply probe_ports (h := h-g) a one
  · intro z bad
    simp only [Pi.sub_apply,agree z bad,Pi.add_apply,add_sub_cancel_right]
  · intro b
    refine ⟨n+t,le_rfl,?_⟩
    have eq : cutTable c (fun x => (h-g) (join e x b)) =
        fun x y => recutTable (join e) (join e) (cutTable c (h-g)) (x,y) (b,b) := by
      funext x y
      simp only [recutTable,cutTable,← commute_mix c e,same]
    rw [eq]
    exact (slices (b,b)).2
  · intro b
    refine ⟨n+t,le_rfl,?_⟩
    have eq : cutTable c (fun y => (h-g) (join e b y)) =
        fun x y => recutTable (join e) (join e) (cutTable c (h-g)) (b,b) (x,y) := by
      funext x y
      simp only [recutTable,cutTable,← commute_mix c e,same]
    rw [eq]
    exact (slices (b,b)).1

theorem turn_unfillable (a : Q) (one : Separated (cutTable e f) 1)
    (hard : Unfillable f c (probeBudget (n+t))) :
    Unfillable (f + g) c n ∨ Expensive g (turnCut c e) t := by
  by_contra! bad
  unfold Unfillable Expensive at bad
  push Not at bad
  obtain ⟨⟨h,agree,s,low,hs⟩,r,other,hr⟩ := bad
  obtain ⟨u,⟨k,le,cost⟩,ok⟩ := turn_completion (g := g) a one other agree low
  have bound : probeBudget (s+r) ≤ probeBudget (n+t) := by
    unfold probeBudget
    gcongr
  exact (hard u ok k cost).not_ge (le.trans bound)

theorem forget_source (one : Separated (cutTable c h) 1)
    (hard : Unfillable (h * f) c n) : Unfillable f c n := by
  intro u agree r low
  have same (z) (bad : Off z) : (h*u) z = (h*f) z := by simp [agree z bad]
  have cost := one.mul low
  rw [one_mul] at cost
  exact hard (h*u) same r cost

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
