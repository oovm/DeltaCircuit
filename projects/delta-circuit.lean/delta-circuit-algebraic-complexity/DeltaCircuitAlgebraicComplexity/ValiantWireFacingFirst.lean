import DeltaCircuitAlgebraicComplexity.ValiantWireFacingTilt

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}


variable {r : ℕ} {F : Table E K w} {J : Finset E} {z : Input E w}

def mark (K : Type) [Field K] (z : Input E w) (e : E) (x : Fin w) : K :=
  if x = z.1 e then 1 else 0

def score (F : Table E K w) (z : Input E w) (J : Finset E) : K :=
  pairing (box K z) (tilt J (mark K z) F)

structure First (F : Table E K w) (z : Input E w) (J : Finset E) : Prop where
  inside : J ⊆ mismatch z
  hit : score F z J ≠ 0
  miss : ∀ U, U ⊂ J → score F z U = 0

theorem first_exists (nz : F z ≠ 0) : ∃ J, First F z J := by
  let pool := (mismatch z).powerset.filter fun J => score F z J ≠ 0
  have some : pool.Nonempty := by
    by_contra no
    have sep (e : E) (he : e ∈ mismatch z) :
        mark K z e (z.1 e) ≠ mark K z e (z.2 e) := by
      simp [mark,Ne.symm (mem_filter.mp he).2]
    apply mul_ne_zero (isolate_on sep) nz
    rw [interpolate]
    apply sum_eq_zero
    intro J mem
    have zero : score F z J = 0 := by
      by_contra h
      exact no ⟨J,mem_filter.mpr ⟨mem,h⟩⟩
    exact mul_eq_zero_of_right _ zero
  obtain ⟨J,hJ,minimum⟩ := exists_min_image pool Finset.card some
  obtain ⟨inside,hit⟩ := mem_filter.mp hJ
  refine ⟨J,mem_powerset.mp inside,hit,fun U hu => ?_⟩
  by_contra bad
  have mem : U ∈ pool := mem_filter.mpr
    ⟨mem_powerset.mpr (hu.1.trans (mem_powerset.mp inside)),bad⟩
  exact (not_lt_of_ge (minimum U mem)) (card_lt_card hu)

theorem First.large (h : First (F - agree K) z J) (pass : Passes r F) : r < J.card := by
  by_contra! small
  have eq := tilt_blind pass J small (mark K z) _ (box_open z)
  apply h.hit
  simpa only [score,pairing,tilt,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_eq_zero] using eq

/-- At the first nonzero level every independent translation of the
one-letter functions leaves the same nonzero answer. -/
theorem First.translate (h : First F z J) (b : E → K) :
    (∑ x, box K z x * ((∏ e ∈ J, (mark K z e (x.1 e) + b e)) * F x)) = score F z J := by
  have expand (x : Input E w) := Finset.prod_add (fun e => mark K z e (x.1 e)) b J
  simp_rw [expand, sum_mul, mul_sum]
  rw [sum_comm]
  have sub (U : Finset E) :
      (∑ x, box K z x * ((∏ e ∈ U, mark K z e (x.1 e)) * (∏ e ∈ J \ U, b e) * F x)) =
        (∏ e ∈ J \ U, b e) * score F z U := by
    unfold score pairing tilt
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  simp_rw [sub]
  rw [sum_eq_single_of_mem J (mem_powerset.mpr (Subset.refl J))]
  · simp
  · intro U mem ne
    rw [h.miss U (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp mem,ne⟩),mul_zero]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
