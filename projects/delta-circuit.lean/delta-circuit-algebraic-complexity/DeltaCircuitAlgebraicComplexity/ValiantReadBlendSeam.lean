import DeltaCircuitAlgebraicComplexity.ValiantReadBlendSize

/-! One formula passes every sparse algebra experiment and every legal path, yet misreads a live single seam. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

variable {K : Type} [Field K] {n k : ℕ}

abbrev mainSlots (n : ℕ) := List.ofFn (fun i : Fin (n+1) => some i)

def paired (K : Type) [Field K] (n k : ℕ) (w : Fin (n+1)) : MvPolynomial (Vars n) K :=
  blend K (slots n) k 0 w 0 0

theorem paired_formula (K : Type) [Field K] (n k : ℕ) (w : Fin (n+1)) :
    Formula (paired K n k w) (48^(k+1)*(n+1)^(3*(k+1))) := by
  obtain ⟨s,t,h⟩ := blend_size K (slots n) k 0 w 0 0
  rw [Fintype.card_fin,show (slots n).length = n+2 by simp [slots]] at h
  exact ⟨s,t,(Nat.le_succ s).trans (h.trans (blend_poly n k))⟩

theorem paired_shape (K : Type) [Field K] (n k : ℕ) (w : Fin (n+1)) :
    (paired K n k w).IsHomogeneous (n+2) ∧ ∀ i, BlockRead.erase i (paired K n k w) = 0 := by
  obtain ⟨deg,del⟩ := cover_blend K (slots n) k 0 w 0 0
  rw [show (slots n).length = n+2 by simp [slots]] at deg
  refine ⟨deg,fun i => del i ?_⟩
  cases i <;> simp [slots,List.mem_ofFn]
  exact em _

theorem paired_read (K : Type) [Field K] (n k : ℕ) (w : Fin (n+1))
    (z : Option (Fin (n+1)) → Fin (n+1) × Fin (n+1)) :
    (paired K n k w).coeff (BlockRead.index z) = eval (BlockRead.unit z) (paired K n k w) := by
  obtain ⟨h,g⟩ := paired_shape K n k w
  exact (BlockRead.read (by simpa using h.totalDegree_le) g z).symm

theorem paired_legal (K : Type) [Field K] {w : Fin (n+1)} (ne : 0 ≠ w)
    (long : 2*(k+1) ≤ n+2) (z : Option (Fin (n+1)) → Fin (n+1) × Fin (n+1))
    (ok : wires z (slots n) 0 0) : (paired K n k w).coeff (BlockRead.index z) = 1 := by
  rw [paired_read]
  exact blend_legal K ne _ _ (by simpa [slots] using long) _ _ _ ok

theorem paired_matches {D : Type} [CommRing D] [Algebra K D] (w : Fin (n+1))
    (u : Vars n → D) (S : Finset (Option (Fin (n+1)))) (few : S.card ≤ k)
    (fixed : ∀ i ∉ S, unitLayer u i) :
    aeval u (paired K n k w) = aeval u (squareEntry K n) :=
  blend_correct u _ (slots_nodup n) S k few (fun i _ => fixed i) 0 w 0 0

/-- Keep all main slots on the zero path and change only the state
at the join to the last slot. Both external endpoints still equal zero. -/
def seam (w : Fin (n+1)) : Option (Fin (n+1)) → Fin (n+1) × Fin (n+1)
  | some _ => (0,0)
  | none => (0,w)

theorem seam_live (w : Fin (n+1)) (i) : seam w i ∈ liveSet n i := by
  cases i with
  | none => simp [seam,liveSet]
  | some j => by_cases h : j = 0 <;> simp [seam,liveSet,h]

theorem seam_main (w : Fin (n+1)) (r : List (Option (Fin (n+1)))) :
    wires (seam w) (mainSlots n ++ r) 0 0 ↔ wires (seam w) r 0 0 := by
  have aux (l : List (Option (Fin (n+1)))) (h : none ∉ l) :
      wires (seam w) (l ++ r) 0 0 ↔ wires (seam w) r 0 0 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      cases i with
      | none => simp at h
      | some x => simp [wires,seam,ih (by simpa using h)]
  exact aux _ (by simp [mainSlots,List.mem_ofFn])

theorem paired_wrong (K : Type) [Field K] {w : Fin (n+1)} (ne : 0 ≠ w)
    (long : 2*(k+1) ≤ n+1) :
    (paired K n k w).coeff (BlockRead.index (seam w)) = 1 ∧
      (squareEntry K n).coeff (BlockRead.index (seam w)) = 0 := by
  have ok : wires (seam w) (mainSlots n) 0 0 := by
    simpa using (seam_main w []).mpr (by simp [wires])
  have bad : ¬wires (seam w) (slots n) 0 0 :=
    fun h => ne (show w = 0 from ((seam_main w [none]).mp h).1).symm
  obtain ⟨deg,del,_⟩ := passes_square K n
  rw [paired_read,← BlockRead.read (by simpa using deg) del,
    squareEntry,unit_entry,ite_eq_right bad]
  exact ⟨blend_prefix K ne (mainSlots n) [none] k (by simpa [mainSlots] using long)
    0 0 0 _ ok,rfl⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
