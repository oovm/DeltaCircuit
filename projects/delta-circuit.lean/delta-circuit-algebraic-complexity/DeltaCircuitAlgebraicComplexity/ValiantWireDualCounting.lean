import DeltaCircuitAlgebraicComplexity.ValiantWireActualRank

/-! Simultaneous high rank need not be special to the desired target.
Count compressions by their descriptions, not by the length of a program. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset Matrix
open scoped Classical

variable {X Y P C K R S : Type} [Fintype X] [Fintype Y] [Fintype P] [Fintype C]
  [Fintype R] [Fintype S] [Field K]

/-- If each input admits some short description of its image under a
surjective additive read, then the read index plus the code can describe
the entire output space. The auxiliary input cancels from the count. -/
theorem cover_count [AddCommGroup X] [AddCommGroup Y]
    (read : P → X →+ Y) (onto : ∀ p, Function.Surjective (read p))
    (decode : C → Y) (cover : ∀ x, ∃ p c, read p x = decode c) :
    Fintype.card Y ≤ Fintype.card P * Fintype.card C := by
  choose lift section_eq using onto
  choose index code enc using cover
  let send : X × Y → X × P × C := fun (x,y) =>
    (x + lift (index x) y,index x,code x)
  have inj : Function.Injective send := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    simp only [send,Prod.mk.injEq] at h
    obtain ⟨shift,idx,key⟩ := h
    rw [← idx] at shift
    have msg := congrArg (read (index x)) shift
    have same : read (index x) u = decode (code x) := by rw [idx,key,enc]
    rw [map_add,map_add,section_eq,section_eq,enc,same] at msg
    have eq := add_left_cancel msg
    subst v
    exact Prod.ext (add_right_cancel shift) rfl
  have bound := Fintype.card_le_of_injective send inj
  simp only [Fintype.card_prod] at bound
  exact Nat.le_of_mul_le_mul_left bound Fintype.card_pos

theorem padded (M : Matrix R S K) {t : ℕ} (low : M.rank ≤ t) :
    ∃ u : Fin t → R → K, ∃ v : Fin t → S → K,
      ∀ i j, M i j = ∑ a, u a i * v a j := by
  obtain ⟨A,fa,f,g,size,eq⟩ := factor_rank (fun i j => M i j)
  have fit : Fintype.card A ≤ Fintype.card (Fin t) :=
    size.trans_le (low.trans_eq (Fintype.card_fin t).symm)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le fit
  let u := Function.extend e f (fun _ => 0)
  let v := Function.extend e g (fun _ => 0)
  refine ⟨u,v,fun i j => (eq i j).trans ?_⟩
  rw [← sum_subset (subset_univ (univ.map e)) (f := fun a => u a i * v a j) (by
    intro a _ ha
    have off : ¬ ∃ x, e x = a := by simpa using ha
    simp [u,Function.extend,off])]
  rw [sum_map]
  exact sum_congr rfl fun a _ => by simp [u,v,e.injective.extend_apply]

theorem high_rank [Fintype K] [AddCommGroup X]
    (read : P → X →+ Matrix R S K) (onto : ∀ p, Function.Surjective (read p))
    (t : ℕ) (gap : Fintype.card P * Fintype.card K ^ ((Fintype.card R + Fintype.card S)*t)
      < Fintype.card K ^ (Fintype.card R * Fintype.card S)) :
    ∃ x, ∀ p, t < (read p x).rank := by
  by_contra! low
  let decode : (Fin t → R → K) × (Fin t → S → K) → Matrix R S K :=
    fun c => Matrix.of fun i j => ∑ a, c.1 a i * c.2 a j
  have enc (x : X) : ∃ p c, read p x = decode c := by
    obtain ⟨p,h⟩ := low x
    obtain ⟨u,v,eq⟩ := padded _ h
    exact ⟨p,(u,v),Matrix.ext eq⟩
  have le := cover_count read onto decode enc
  rw [show Fintype.card (Matrix R S K) = Fintype.card (R → S → K) from
      Fintype.card_congr Matrix.of.symm] at le
  simp only [Fintype.card_prod,Fintype.card_fun, Fintype.card_fin,← pow_mul,← pow_add] at le
  rw [mul_comm (Fintype.card S) (Fintype.card R),← add_mul] at le
  exact (not_lt_of_ge le) gap

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
