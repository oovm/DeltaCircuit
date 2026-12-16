import DeltaCircuitAlgebraicComplexity.ValiantWireFacingBox

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}


variable {B : Type} {F G : Table E K w}

/-- Use a fixed palette of first-end weights. Only the subset of
activated wires and the selected palette entries vary. -/
def tilt (J : Finset E) (t : E → Fin w → K) (F : Table E K w) : Table E K w :=
  fun x => (∏ e ∈ J, t e (x.1 e)) * F x

def Tests (p : B → Fin w → K) (F G : Table E K w) : Prop :=
  ∀ (J : Finset E) (b : E → B) (H : Table E K w), OpenOn ∅ H →
    pairing H (tilt J (p ∘ b) F) = pairing H (tilt J (p ∘ b) G)

theorem interpolate (F : Table E K w) (z : Input E w) (t : E → Fin w → K) :
    isolate z t z * F z =
      ∑ J ∈ (mismatch z).powerset, (∏ e ∈ mismatch z \ J, -t e (z.2 e)) *
        pairing (box K z) (tilt J t F) := by
  rw [← read_isolate]
  unfold pairing
  simp only [mul_sum]
  rw [sum_comm (s := (mismatch z).powerset)]
  apply sum_congr rfl
  intro x _
  unfold isolate
  simp only [sub_eq_add_neg]
  rw [Finset.prod_add (fun e => t e (x.1 e)) (fun e => -t e (z.2 e)),mul_sum,sum_mul]
  apply sum_congr rfl
  intro J _
  unfold tilt
  ring

theorem tests_iff [Nonempty B] {p : B → Fin w → K}
    (sep : ∀ x y, x ≠ y → ∃ b, p b x ≠ p b y) :
    Tests p F G ↔ F = G := by
  refine ⟨fun h => ?_,fun eq _ _ _ _ => by rw [eq]⟩
  funext z
  have ex (e : E) : ∃ b, e ∈ mismatch z → p b (z.1 e) ≠ p b (z.2 e) := by
    by_cases he : e ∈ mismatch z
    · obtain ⟨b,hb⟩ := sep _ _ (mem_filter.mp he).2
      exact ⟨b,fun _ => hb⟩
    · exact ⟨Classical.arbitrary _,fun mem => (he mem).elim⟩
  choose b hb using ex
  apply mul_left_cancel₀ (isolate_on (t := p ∘ b) (z := z) hb)
  rw [interpolate,interpolate]
  exact sum_congr rfl fun J _ => congrArg _ (h J b _ (box_open z))

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
