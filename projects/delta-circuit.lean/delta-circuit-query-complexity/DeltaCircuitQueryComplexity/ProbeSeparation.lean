import DeltaCircuit.AdaptiveProbe
import DeltaCircuitQueryComplexity.OrQueryLowerBound

namespace DeltaCircuit.QueryComplexity

open DeltaCircuit.BooleanComplexity DeltaCircuit.Budget DeltaCircuit.Probe

variable {n : Nat}

abbrev Word (n : Nat) := Fin n → Bool

def readBit (i : Fin n) (x : Word n) := x i
def readParity (mask x : Word n) := parity n (fun i => mask i && x i)

/-- 已被当前历史与基点区分开的单比特邻居。 -/
noncomputable def separated (x : Word n) (r : Pairs (Word n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => ¬ r x (flipInput x i)

theorem separated_mem (x : Word n) (r : Pairs (Word n)) (i : Fin n) :
    i ∈ separated x r ↔ ¬ r x (flipInput x i) := by
  classical
  simp [separated]

/-- 每个新分离的邻居都只能来自基点这次实际查询的位置。 -/
theorem single_step (x : Word n) {r r' : Pairs (Word n)} {k : Nat}
    (step : Refine readBit r k r') :
    (separated x r').card ≤ (separated x r).card + k := by
  classical
  obtain ⟨rfl, q, stable, update⟩ := step
  have sub : separated x r' ⊆ insert (q x) (separated x r) := by
    intro i member
    rw [Finset.mem_insert, separated_mem]
    by_cases eq : i = q x
    · exact .inl eq
    right
    intro sameBefore
    apply (separated_mem x r' i).mp member
    apply (update _ _).mpr
    refine ⟨sameBefore, ?_⟩
    rw [← stable _ _ sameBefore]
    exact (flipInput_other x (Ne.symm eq)).symm
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

/-- 任何基点的任意一组敏感方向给出独立于最优策略的查询下界。 -/
theorem sensitive_witness (x : Word n) (f : Word n → Bool) (s : Finset (Fin n))
    (sensitive : ∀ i ∈ s, f (flipInput x i) ≠ f x) {b : Nat} (small : b < s.card) :
    Witness (Refine readBit) (fun _ _ => True) (Solved f) b
      (fun r => (separated x r).card) := by
  constructor
  · classical
    simp [separated]
  · exact fun {_ _ _} h => single_step x h
  · intro r done
    apply Nat.lt_of_lt_of_le small
    apply Finset.card_le_card
    intro i hi
    exact (separated_mem _ _ _).mpr fun h => sensitive i hi (done _ _ h).symm

/-- 任意有限查询列表都可按顺序读取。 -/
private theorem askList {X Q : Type*} (answer : Q → X → Bool) (qs : List Q) :
    Run (Ask answer) (fun _ => []) (fun x => qs.map (fun q => answer q x)) qs.length := by
  induction qs with
  | nil => exact .initial
  | cons q qs ih => exact ih.extend ⟨rfl, fun _ => q, fun _ => rfl⟩

theorem bit_upper (f : Word n → Bool) : Computes readBit f n := by
  let qs := List.finRange n
  refine ⟨_, _, askList readBit qs, (decodes_iff _ _).mpr ?_, by simp [qs]⟩
  intro x y h
  apply congrArg f
  funext i
  have eq : qs.map (fun j => readBit j x) = qs.map (fun j => readBit j y) := h
  exact List.map_inj_left.mp eq i (by simp [qs])

theorem parity_bit_iff (b : Nat) : Computes readBit (parity n) b ↔ n ≤ b := by
  constructor
  · intro ok
    by_contra! small
    apply (lower_bound_iff _ _ _).mpr _ ok
    refine ⟨_, sensitive_witness (allFalse n) (parity n) Finset.univ ?_ (by simpa using small)⟩
    intro i _
    rw [parity_flip]
    cases parity n (allFalse n) <;> decide
  · intro enough
    obtain ⟨t, k, path, done, cheap⟩ := bit_upper (parity n)
    exact ⟨t, k, path, done, cheap.trans enough⟩

/-- 对非空字，一次任意子集奇偶查询足够；零次查询只能给出常量。 -/
theorem parity_mask_iff (positive : 0 < n) (b : Nat) :
    Computes readParity (parity n) b ↔ 1 ≤ b := by
  constructor
  · rintro ⟨t, k, path, done, cheap⟩
    cases path with
    | initial =>
      obtain ⟨read, ok⟩ := done
      let i : Fin n := ⟨0, positive⟩
      have h := (ok (flipInput (allFalse n) i)).symm.trans (ok (allFalse n))
      rw [parity_flip] at h
      cases e : parity n (allFalse n) <;> simp [e] at h
    | extend _ move => have := move.1; omega
  · intro enough
    refine ⟨_, _, askList readParity [fun _ : Fin n => true], ⟨fun l => l.headD false, ?_⟩, enough⟩
    intro x
    simp [readParity]

theorem parity_separation (n : Nat) (large : 2 ≤ n) :
    Computes readParity (parity n) 1 ∧ ¬ Computes readBit (parity n) 1 := by
  rw [parity_mask_iff (by omega), parity_bit_iff]
  omega

end DeltaCircuit.QueryComplexity
