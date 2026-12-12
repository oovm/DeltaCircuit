import DeltaCircuitInteractive.PCPExpansionRounding

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

open Walk

variable {X P : Type} [Fintype X] [Fintype P] [DecidableEq P]

def majority {Y : Type} [Fintype Y] (S : Y → Bool) : Bool :=
  decide (weight (fun y => !S y) < weight S)

theorem majority_cost {Y : Type} [Fintype Y] {p : Seed.Tuple Y} (hp : CutBound p 4)
    (S : Y → Bool) :
    changed S (fun _ => majority S) ≤ 4 * ∑ y, ∑ j, bit (S y && !S (p j y)) := by
  rcases le_or_gt (weight S) (weight (fun y => !S y)) with h | h
  · have eq : majority S = false := by simp [majority, not_lt_of_ge h]
    simp only [changed, eq, show ∀ b : Bool, (b != false) = b by intro b; cases b <;> rfl]
    exact hp S h
  · have eq : majority S = true := by simp [majority, h]
    have bound := hp (fun y => !S y) (by simpa using h.le)
    have turn : (∑ y, ∑ j, bit (!S y && !!S (p j y))) =
        ∑ y, ∑ j, bit (S y && !S (p j y)) := by
      rw [sum_comm, sum_comm (f := fun y j => bit (S y && !S (p j y)))]
      exact sum_congr rfl fun j _ => flip_exits (p j) S
    rw [← turn]
    simp only [changed, eq, show ∀ b : Bool, (b != true) = !b by intro b; cases b <;> rfl]
    exact bound

abbrev Group (a : X → P) (v : P) := {x : X // a x = v}

def internal (a : X → P) (p : ∀ v, Seed.Tuple (Group a v)) : Seed.Tuple X :=
  fun j =>
    let e := Equiv.sigmaFiberEquiv a
    (e.symm.trans (Equiv.sigmaCongrRight (fun v => p v j))).trans e

omit [Fintype X] [Fintype P] [DecidableEq P] in
theorem internal_apply (a : X → P) (p : ∀ v, Seed.Tuple (Group a v)) (v : P)
    (x : Group a v) (j : Fin 7) : internal a p j x.val = (p v j x).val := by
  let e := Equiv.sigmaFiberEquiv a
  change internal a p j (e ⟨v,x⟩) = _
  change e ((Equiv.sigmaCongrRight (fun v => p v j)) (e.symm (e ⟨v,x⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem group_sum (a : X → P) (f : X → ℕ) :
    ∑ x, f x = ∑ v, ∑ x : Group a v, f x.val := by
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv a) f, Fintype.sum_sigma]
  rfl

theorem grouped_cut (a : X → P) {p : ∀ v, Seed.Tuple (Group a v)}
    (hp : ∀ v, CutBound (p v) 4) (across : Equiv.Perm X)
    (coarse : ∀ B : P → Bool, min (weight (B ∘ a)) (weight (fun x => !B (a x))) ≤
      3 * outgoingCount across (B ∘ a)) :
    CutBound (combine (internal a p) across) 16 := by
  apply combine_cut
  intro S
  let B := fun v => majority (fun x : Group a v => S x.val)
  refine ⟨B ∘ a, ?_, coarse B⟩
  rw [changed, weight, group_sum a, group_sum a (fun x =>
    ∑ j, bit (S x && !S (internal a p j x))), mul_sum]
  refine sum_le_sum fun v _ => ?_
  have own (x : Group a v) : a x.val = v := x.property
  simp only [Function.comp_apply, own, internal_apply]
  exact majority_cost (hp v) (fun x => S x.val)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
