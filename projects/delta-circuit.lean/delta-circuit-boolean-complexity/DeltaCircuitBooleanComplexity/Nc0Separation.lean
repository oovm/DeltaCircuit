import DeltaCircuitBooleanComplexity.Nc0Cone

namespace DeltaCircuit.BooleanComplexity

open ModPrime

/-- A signed disjunction, including the two zero-arity constants. -/
def disjoin (b : Bool) (s : List Nat) : Node Bool Bool booleanSpecification :=
  ⟨.mixing s.length {
    evaluate := fun x => anyPort x != b
    deltaEvaluate := fun x dx => anyPort x != anyPort (fun i => x i != dx i) }, s, rfl⟩

theorem disjoin_exact (b : Bool) (s : List Nat) :
    (disjoin b s).gate.IsExact booleanSpecification.perturbValue := by
  intro x dx
  change ((anyPort x != b) != (anyPort x != anyPort (fun i => x i != dx i))) =
    (anyPort (fun i => x i != dx i) != b)
  cases b <;> cases anyPort x <;> cases anyPort (fun i => x i != dx i) <;> rfl

theorem disjoin_eval (b : Bool) (s : List Nat) (a : Nat → Bool) :
    (disjoin b s).evaluate a = (s.any a != b) := by
  change (anyPort (fun i : Fin s.length => a (s.get i)) != b) = _
  apply congrArg (· != b)
  rw [Bool.eq_iff_iff, anyPort_iff, List.any_eq_true]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨s.get i, List.get_mem .., hi⟩
  · rintro ⟨j, hj, h⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hj
    exact ⟨i, h⟩

def oneDisjunction (n : Nat) (b : Bool) (s : List Nat) (valid : ∀ j ∈ s, j < n) :
    BoolCircuit where
  inputs := n
  nodes := [disjoin b s]
  outputs := [n]
  wellFormed := by
    intro i j hj
    have lt : i.val < 1 := i.isLt
    have eq : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (show i.val = 0 by omega)
    subst i
    exact valid j hj
  outputs_valid := by simp

variable (n : Nat) (b : Bool) (s : List Nat) (valid : ∀ j ∈ s, j < n)

theorem oneDisjunction_depth : (oneDisjunction n b s valid).depth = 1 := by
  have flat (xs : List Nat) :
      xs.foldl (fun acc j => max acc (if j < n then 0 else
        (([] : List Nat)[j - n]?).getD 0)) 0 = 0 := by
    induction xs <;> simp_all
  unfold Circuit.depth Circuit.layers
  change List.foldl max 0 ([] ++ [List.foldl (fun acc j => max acc (if j < n then 0 else
    (([] : List Nat)[j - n]?).getD 0)) 0 s + 1]) = 1
  rw [flat]
  rfl

theorem oneDisjunction_basis : DeMorganCircuit (oneDisjunction n b s valid) := by
  intro i
  have lt : i.val < 1 := i.isLt
  have eq : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (show i.val = 0 by omega)
  subst i
  change DeMorganNode (disjoin b s)
  exact ⟨fun _ => false, b, fun a => by simp [disjoin_eval, show (disjoin b s).sources = s from rfl]⟩

theorem oneDisjunction_computes (f : BooleanFn n)
    (eq : ∀ (a : Nat → Bool) (x : Fin n → Bool), (∀ i : Fin n, a i = x i) →
      (s.any a != b) = f x) :
    ComputesAt (oneDisjunction n b s valid) ⟨0, Nat.zero_lt_one⟩ f := by
  intro x y run
  obtain ⟨a, input, output, consistent⟩ := run
  rw [← output]
  have h := consistent ⟨0, Nat.zero_lt_one⟩
  change a n = (disjoin b s).evaluate a at h
  exact h.trans ((disjoin_eval b s a).trans (eq a x input))

def wideOr (n : Nat) : BooleanFn n := fun x => anyPort x

theorem wideOr_in_ac0 : InAC0 wideOr := by
  refine ⟨1, 1, 0, 0, fun m _ => ?_⟩
  let xs := List.ofFn (fun i : Fin m => i.val)
  have hv : ∀ j ∈ xs, j < m := by
    intro j hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    exact i.isLt
  refine ⟨oneDisjunction m false xs hv, rfl, oneDisjunction_basis m false xs hv,
    (oneDisjunction_depth ..).le, by simp [Circuit.size, oneDisjunction], _,
    oneDisjunction_computes m false xs hv (wideOr m) ?_⟩
  intro a x input
  rw [Bool.bne_false, wideOr, Bool.eq_iff_iff, List.any_eq_true, anyPort_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    exact ⟨i, (input i).symm.trans h⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.val, List.mem_ofFn.mpr ⟨i, rfl⟩, (input i).trans hi⟩

theorem wideOr_not_in_nc0 : ¬ InNC0 wideOr := by
  rintro ⟨r, a, k, N, family⟩
  obtain ⟨c, len, gates, depth, _, port, computes⟩ := family (N + 2^r + 1)
    (Nat.le_trans (Nat.le_add_right N _) (Nat.le_succ _))
  obtain ⟨S, size, agrees⟩ := binary_output_cone c gates port _ computes
  have small : S.card < (Finset.univ : Finset (Fin c.inputs)).card := by
    have h := size.trans (Nat.pow_le_pow_right (by decide) depth)
    rw [Finset.card_fin]
    conv_rhs => rw [len]
    exact lt_of_le_of_lt h (Nat.lt_succ_of_le (Nat.le_add_left _ _))
  obtain ⟨i, _, absent⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  have same := agrees (fun _ => false) (fun j => decide (j = i)) (by
    intro j hj
    simp [show j ≠ i from fun eq => absent (eq ▸ hj)])
  have hit : wideOr c.inputs (fun j => decide (j = i)) = true :=
    (anyPort_iff _).mpr ⟨i, by simp⟩
  have miss : wideOr c.inputs (fun _ => false) ≠ true := by
    simp [wideOr, anyPort_iff]
  exact miss (same.trans hit)

theorem nc0_strict_subset_ac0 : {f | InNC0 f} ⊂ {f | InAC0 f} :=
  ⟨fun _ h => nc0_subset_ac0 h, fun h => wideOr_not_in_nc0 (h (a := wideOr) wideOr_in_ac0)⟩

end DeltaCircuit.BooleanComplexity
