import DeltaCircuitAlgebraicComplexity.ValiantWireFacingProbe

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}


variable {r : ℕ} {F : Table E K w}

theorem mismatch_flip (s : E → Bool) (z : Input E w) :
    mismatch (orient s z) = mismatch z := by
  ext e
  cases he : s e <;> simp [mismatch,orient,he,ne_comm]

/-- In characteristic two, every far nonzero discrepancy in a
swap-invariant candidate is paired with a distinct copy of itself. -/
theorem passes_of_near (two : (1 : K) + 1 = 0)
    (symm : ∀ s z, F (orient s z) = F z)
    (near : ∀ z, (mismatch z).card ≤ r → F z = agree K z) : Passes r F := by
  intro J size H test
  let pick (L : Finset E) : E → Bool :=
    fun e => if h : (L \ J).Nonempty then decide (e = h.choose) else false
  have shut (L : Finset E) (e : E) (he : e ∈ J) : pick L e = false := by
    unfold pick
    split
    · rename_i h
      have bad := (mem_sdiff.mp h.choose_spec).2
      simp [show e ≠ h.choose from fun eq => bad (eq ▸ he)]
    · rfl
  unfold pairing
  rw [← sub_eq_zero,← sum_sub_distrib]
  apply sum_involution (fun z _ => orient (pick (mismatch z)) z)
  · intro z _
    have same (s : E → Bool) : agree K (orient s z) = agree K z := by
      have iff : (orient s z).1 = (orient s z).2 ↔ z.1 = z.2 := by
        rw [funext_iff,funext_iff]
        apply forall_congr'
        intro e
        cases he : s e <;> simp [orient,he]
        exact eq_comm
      unfold agree
      by_cases eq : z.1 = z.2 <;> simp [iff,eq]
    rw [test _ (shut _) z,symm,same,← two_mul,show (2 : K) = 0 from by
      rw [one_add_one_eq_two] at two; exact two,zero_mul]
  · intro z _ nz same
    have far : (mismatch z \ J).Nonempty := by
      by_contra no
      have sub : mismatch z ⊆ J := by
        intro e he
        exact by_contra fun hn => no ⟨e,mem_sdiff.mpr ⟨he,hn⟩⟩
      exact nz (by rw [near z ((card_le_card sub).trans size),sub_self])
    have at_e := congrFun (congrArg Prod.fst same) far.choose
    have diff := (mem_filter.mp (mem_sdiff.mp far.choose_spec).1).2
    exact diff (by simpa [orient,pick,far] using at_e.symm)
  · exact fun _ _ => mem_univ _
  · intro z _
    rw [mismatch_flip,orient_twice]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
