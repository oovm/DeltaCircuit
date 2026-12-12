import DeltaCircuitInteractive.PCPPathConstraints
import DeltaCircuitInteractive.PCPFGLSSScore

namespace DeltaCircuit.Interactive.PCP.Verifier

open Finset
open scoped Classical

variable {X A R : Type} {q : ℕ} (V : Verifier X A R q) (x : X)

/-- Forget the answer history. Its inverse replays the very same proof. -/
noncomputable def pathHits (w : A → Bool) :
    FGLSS.Hits (V.paths x) w ≃ {r : R // V.accept x r w = true} where
  toFun p := ⟨p.val.1, ((V.paths_iff x p.val w).mp p.property).2⟩
  invFun r :=
    ⟨⟨r.val, (V.transcripts x r.val).hist w, (V.transcripts x r.val).covers w⟩,
      (V.paths_iff x _ w).mpr ⟨rfl, r.property⟩⟩
  left_inv := by
    rintro ⟨⟨r, l⟩, hp⟩
    have same := ((V.paths_iff x ⟨r, l⟩ w).mp hp).1
    exact Subtype.ext (congrArg (Sigma.mk r) (Subtype.ext same))
  right_inv := fun _ => rfl

variable [Fintype R]

theorem path_score (w : A → Bool) : score (V.paths x) w = V.accepted x w := by
  rw [← FGLSS.hits_card, Fintype.card_congr (V.pathHits x w)]
  unfold accepted
  rw [Fintype.card_subtype, ← sum_filter]
  simp

/-- Counting realized answer patterns avoids the exponential cost of
listing answers on the union of all branches. -/
theorem path_vertex_bound :
    Fintype.card (FGLSS.Vertex (V.paths x)) ≤ Fintype.card R * 2^q := by
  have inj : Function.Injective (fun v : FGLSS.Vertex (V.paths x) => v.1) := by
    rintro ⟨p, a, ha⟩ ⟨t, b, hb⟩ (eq : p = t)
    subst t
    have same := (V.transcripts x p.1).unique_answer p.2 a b ha hb
    subst b
    rfl
  refine (Fintype.card_le_of_injective _ inj).trans ?_
  unfold PathIndex
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : R, 2^q := sum_le_sum fun r _ => by
      rw [Fintype.card_coe]
      exact (V.transcripts x r).size
    _ = _ := by simp

end DeltaCircuit.Interactive.PCP.Verifier
