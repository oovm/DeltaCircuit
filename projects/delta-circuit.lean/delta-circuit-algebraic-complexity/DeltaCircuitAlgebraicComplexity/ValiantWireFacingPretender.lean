import DeltaCircuitAlgebraicComplexity.ValiantWireFacingPadding

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}


variable {r b k t : ℕ}

/-- Keep the common chart and all native constraints of the packed
problem, but record the actual output instead of prescribing equality. -/
def ChartsFor (m b : ℕ) (F : Table E K w) : Prop :=
  ∃ (I T : Type) (_ : Fintype I) (_ : Fintype T)
    (a : I → Ends E Bool) (j : T → Word E w) (d : Word E w → T → K) (C : I → Matrix T T K),
    Fintype.card I ≤ b ∧ Function.Injective j ∧
    Fintype.card T ≤ 2 * Fintype.card I * w^(Fintype.card E-m) ∧
    (∀ i, m ≤ crossings (a i)) ∧
    (∀ i, (C i).rank ≤ w^(Fintype.card E-crossings (a i))) ∧
    (∀ i, (read (a i).1 (liftCore d (a i).1 (C i))).submatrix j j = C i) ∧
    (∀ i, cutRank (a i) (liftCore d (a i).1 (C i)) ≤ 1) ∧
    ∀ z, F z = ∑ i, liftCore d (a i).1 (C i) z

theorem charts_agree :
    ChartsFor m b (agree K : Table E K w) ↔ Packed K E m w b :=
  ⟨fun h => ⟨h⟩,Packed.data⟩

theorem charts_of_face {F : Table E K w} (pos : 0 < w) (o : Input E w)
    (wide : m ≤ Fintype.card E) (s : E → Bool) :
    ChartsFor m (cutRank (face s) F) F := by
  obtain ⟨J,fJ,U,V,len,total⟩ := factor_cut (face s) F o
  let c : J → Ends E Bool := fun _ => face s
  have width' (i : J) : m ≤ crossings (c i) := by rwa [show c i = face s from rfl,width]
  obtain ⟨W,supp,dim⟩ := own_support pos width' o U V
  obtain ⟨T,fT,j,d,inj,count,chart⟩ := choose_chart W
  have eq := supp.restore chart
  refine ⟨J,T,fJ,fT,c,j,d,core j o c U V,len.le,inj,?_,width',core_rank pos,?_,?_,?_⟩
  · simp only [Word,Fintype.card_fun,Fintype.card_fin] at count
    exact Nat.le_of_add_le_add_right (count.le.trans (dim.trans_eq (Nat.add_comm _ _)))
  · intro i
    rw [← eq i]
    rfl
  · intro i
    rw [← eq i]
    apply cutRank_le
    simp only [piece,splice_left,splice_right]
    exact Separated.single _ _
  · intro z
    simp_rw [← eq]
    exact total z

theorem fits_radius_false [CharP K 2] (fit : FitsBoth k m w t)
    (points : wireCount m ≤ w) (large : 2^(8*k) < w) :
    ∃ b < w^(8*k+1), ∃ F : Table (Fin (wireCount m)) K w,
      ChartsFor m b F ∧ Passes (8*k) F ∧ F ≠ agree K := by
  have wide : m ≤ Fintype.card (Fin (wireCount m)) := by
    rw [Fintype.card_fin]
    exact (Nat.lt_two_pow_self (n := m)).le.trans (le_max_left _ _)
  have gap : 8*k < Fintype.card (Fin (wireCount m)) := fit.large.trans wide
  obtain ⟨F,wrong,pass,small⟩ := cheap_false_table (K := K) gap
    (by rwa [Fintype.card_fin]) large
  have pos : 0 < w := (Nat.zero_le _).trans_lt fit.tall
  let s : Fin (wireCount m) → Bool := fun _ => false
  exact ⟨_,small s,F,charts_of_face pos (dup fun _ => ⟨0,pos⟩) wide s,pass,wrong⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
