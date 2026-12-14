import DeltaCircuitAlgebraicComplexity.ValiantSweepFormula

/-! Truncate the expansion of the diagonal test. On inputs with few
disagreements no nonzero term is lost, over any field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K : Type} [Field K] {d k : ℕ}

def breaksAt (z : Ports Q d) := univ.filter fun i => z.1 i ≠ z.2 i

def penalty (K : Type) [Field K] (z : Ports Q d) (i : Fin d) : K :=
  if z.1 i = z.2 i then 0 else -1

def shortSets (d k : ℕ) := (univ : Finset (Fin d)).powerset.filter fun s => s.card ≤ k

def sieve (K : Type) [Field K] (k : ℕ) (z : Ports Q d) : K :=
  ∑ s ∈ shortSets d k, ∏ i ∈ s, penalty K z i

theorem sieve_near (K : Type) [Field K] {z : Ports Q d} (near : (breaksAt z).card ≤ k) :
    sieve K k z = if z.1 = z.2 then 1 else 0 := by
  have full : sieve K k z = ∏ i, (1 + penalty K z i) := by
    rw [prod_one_add]
    apply sum_subset (filter_subset _ _)
    intro s hs out
    have notSub : ¬ s ⊆ breaksAt z := fun sub =>
      out (mem_filter.mpr ⟨hs,(card_le_card sub).trans near⟩)
    obtain ⟨i,hi,miss⟩ := not_subset.mp notSub
    have e : z.1 i = z.2 i := by simpa [breaksAt] using miss
    exact prod_eq_zero hi (by simp [penalty,e])
  rw [full]
  split
  next e => simp [penalty,e]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [penalty,hi])

theorem sieve_diag (K : Type) [Field K] (k : ℕ) {z : Ports Q d} (e : z.1 = z.2) :
    sieve K k z = 1 := by
  rw [sieve_near K (by simp [breaksAt,e])]
  simp [e]

theorem sieve_far {z : Ports Q d} (off : Off z) (nz : sieve K k z ≠ 0) :
    k < (breaksAt z).card := by
  by_contra! h
  exact nz ((sieve_near K h).trans (by simp [show z.1 ≠ z.2 from off]))

private theorem one_side {X : Type} (b : Bool) (f : X → K) :
    Separated (fun x y => f (if b then y else x)) 1 := by
  cases b
  · simpa using Separated.single f (fun _ : X => (1 : K))
  · simpa using Separated.single (fun _ : X => (1 : K)) f

variable [Fintype Q]

theorem penalty_cost (K : Type) [Field K] (c : Side) (i : Fin d) :
    Separated (fun x y : Ports Q d => penalty K (join c x y) i) (Fintype.card Q) := by
  let u := fun q (z : Ports Q d) => if z.1 i = q then (1 : K) else 0
  let v := fun q (z : Ports Q d) => if q = z.2 i then (0 : K) else -1
  have eq : (fun x y : Ports Q d => penalty K (join c x y) i) =
      fun x y => ∑ q : Q, u q (if c i.val then y else x) *
        v q (if c (i.val+1) then y else x) := by
    funext x y
    rw [sum_eq_single ((if c i.val then y else x).1 i)]
    · cases h : c i.val <;> cases e : c (i.val+1) <;> simp [u,v,penalty,join,h,e]
    · intro q _ ne
      simp [u,Ne.symm ne]
    · simp
  rw [eq,← Nat.mul_one (Fintype.card Q)]
  exact Separated.sum (F := fun q x y => u q (if c i.val then y else x) *
    v q (if c (i.val+1) then y else x)) (fun q =>
      (one_side (c i.val) (u q)).mul (one_side (c (i.val+1)) (v q)))

def charge (w d k : ℕ) := ∑ s ∈ shortSets d k, w ^ s.card

theorem sieve_cost (K : Type) [Field K] (c : Side) (d k : ℕ) :
    Separated (fun x y : Ports Q d => sieve K k (join c x y)) (charge (Fintype.card Q) d k) := by
  apply separated_batch (F := fun s x y => ∏ i ∈ s, penalty K (join c x y) i)
    (r := fun s : Finset (Fin d) => Fintype.card Q ^ s.card)
  intro s hs
  clear hs
  induction s using Finset.induction_on with
  | empty =>
    simpa using Separated.single (fun _ : Ports Q d => (1 : K)) (fun _ : Ports Q d => (1 : K))
  | @insert i s hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi, pow_succ']
    exact (penalty_cost K c i).mul ih

theorem charge_le {w : ℕ} (pos : 0 < w) (d k : ℕ) :
    charge w d k ≤ 2^d * w^k := by
  have cnt : (shortSets d k).card ≤ 2^d := by
    simpa [shortSets] using card_le_card (filter_subset (fun s => s.card ≤ k)
      (univ : Finset (Fin d)).powerset)
  have sum := sum_le_card_nsmul (shortSets d k) (fun s => w ^ s.card) (w^k)
    (fun _ hs => Nat.pow_le_pow_right pos (mem_filter.mp hs).2)
  exact sum.trans (Nat.mul_le_mul_right _ cnt)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
