import DeltaCircuitAlgebraicComplexity.ValiantWireFacingBinary

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E : Type} [Field K] [Fintype E] {w : ℕ}

variable {F G : Table E K w} {p : Press E K w} {z : Input E w}

/-- Positions consumed by the common contraction. -/
def Press.used : Press E K w → Finset E
  | .start => ∅
  | .step t e _ => insert e t.used

theorem Press.forget (q : Press E K w) {e : E} (mem : e ∈ q.used)
    (F : Table E K w) (x : Input E w) (a b : Fin w) :
    q.run F (putPair x e a b) = q.run F x := by
  induction q generalizing x with
  | start => simp [used] at mem
  | step t i u ih =>
    rw [used,mem_insert] at mem
    rw [run,pinch_apply,pinch_apply]
    rcases mem with eq | old
    · subst i
      simp only [putPair,Function.update_idem]
    · by_cases eq : e = i
      · subst i
        simp only [putPair,Function.update_idem]
      refine sum_congr rfl fun j _ => congrArg (fun s => u j * s) ?_
      refine sum_congr rfl fun k _ => congrArg (fun s => u k * s) ?_
      change t.run F (putPair (putPair x e a b) i j k) = t.run F (putPair x i j k)
      have commute : putPair (putPair x e a b) i j k = putPair (putPair x i j k) e a b := by
        apply Prod.ext <;> funext l <;> by_cases hi : l = i
        all_goals first
          | solve | subst l; simp [putPair,Ne.symm eq]
          | solve | by_cases he : l = e <;> simp [putPair,hi,he,eq]
      rw [commute,ih old]

theorem BottomHit.fresh (h : BottomHit F p z) {e : E} (he : e ∈ mismatch z) :
    e ∉ p.used := by
  intro mem
  have zero := h.below p _ (put_short z he (z.1 e))
  rw [p.forget mem] at zero
  exact h.hit zero

theorem Press.kill (q : Press E K w) {e : E} (fresh : e ∉ q.used)
    (x : Input E w) (diff : x.1 e ≠ x.2 e) : q.run (agree K) x = 0 := by
  induction q generalizing x with
  | start => exact if_neg (fun eq => diff (congrFun eq e))
  | step t i u ih =>
    have ne : e ≠ i := fun eq => fresh (by simp [used,eq])
    have old : e ∉ t.used := fun mem => fresh (by simp [used,mem])
    rw [run,pinch_apply]
    refine sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
    refine sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
    apply ih old
    simpa only [Function.update_of_ne ne] using diff

omit [Fintype E] in
theorem Press.add (q : Press E K w) (F G : Table E K w) :
    q.run (F + G) = q.run F + q.run G := by
  induction q with
  | start => rfl
  | step t i u ih =>
    funext x
    simp only [run,ih,pinch_apply,Pi.add_apply,mul_add,sum_add_distrib]

theorem BottomHit.cancel (h : BottomHit F p z) (total : F + G = agree K)
    {e : E} (he : e ∈ mismatch z) (x : Input E 2) (fix : x.1 e = x.2 e) :
    p.run G (sampleBits z x) = -p.run F (sampleBits z x) := by
  have diff : e ∈ mismatch (sampleBits z x) := by
    rw [sample_mismatch]
    exact mem_filter.mpr ⟨he,fix⟩
  have eq := p.kill (h.fresh he) _ (mem_filter.mp diff).2
  rw [← total,p.add,Pi.add_apply,add_comm] at eq
  exact eq_neg_of_add_eq_zero_left eq

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
