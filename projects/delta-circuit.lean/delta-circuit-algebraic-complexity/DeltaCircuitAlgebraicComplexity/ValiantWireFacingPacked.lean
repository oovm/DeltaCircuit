import DeltaCircuitAlgebraicComplexity.ValiantWireFacingCore

/-! A small common coordinate array for exact equality. A separate
native-rank hypothesis is needed when decoding arbitrary input arrays:
the low ranks on the oriented blocks alone do not enforce that condition. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}

open Module

variable {T : Type} [Fintype T] {b : ℕ}

structure Packed (K E : Type) [Field K] [Fintype E] (m w b : ℕ) : Prop where
  data : ∃ (I T : Type) (_ : Fintype I) (_ : Fintype T)
    (a : I → Ends E Bool) (j : T → Word E w) (d : Word E w → T → K) (C : I → Matrix T T K),
    Fintype.card I ≤ b ∧ Function.Injective j ∧
    Fintype.card T ≤ 2 * Fintype.card I * w^(Fintype.card E-m) ∧
    (∀ i, m ≤ crossings (a i)) ∧
    (∀ i, (C i).rank ≤ w^(Fintype.card E-crossings (a i))) ∧
    (∀ i, (read (a i).1 (liftCore d (a i).1 (C i))).submatrix j j = C i) ∧
    (∀ i, cutRank (a i) (liftCore d (a i).1 (C i)) ≤ 1) ∧
    ∀ z, agree K z = ∑ i, liftCore d (a i).1 (C i) z

theorem pack (pos : 0 < w) (sum : WireSum K E m w b) (o : Input E w) :
    Packed K E m w b := by
  obtain ⟨J,fJ,c,U,V,len,wide,total⟩ := (products_iff o).mpr sum
  obtain ⟨W,supp,dim⟩ := own_support pos wide o U V
  obtain ⟨T,fT,j,d,inj,count,chart⟩ := choose_chart W
  have eq := supp.restore chart
  refine ⟨J,T,fJ,fT,c,j,d,core j o c U V,len,inj,?_,wide,core_rank pos,?_,?_,?_⟩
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

theorem Packed.decode (h : Packed K E m w b) : WireSum K E m w b := by
  obtain ⟨I,T,fI,fT,a,j,d,C,len,_,_,wide,_,_,native,total⟩ := h.data
  let F := fun i => liftCore d (a i).1 (C i)
  refine ⟨I,fI,a,F,fun i => cutRank (a i) (F i),wide,?_,total,?_⟩
  · exact fun i => factor_rank _
  · have ub := sum_le_sum (s := univ) fun i _ => native i
    exact ub.trans (by simpa using len)

theorem packed_iff (pos : 0 < w) (o : Input E w) :
    Packed K E m w b ↔ WireSum K E m w b :=
  ⟨Packed.decode,fun sum => pack pos sum o⟩

theorem packed_first_two (K : Type) [Field K]
    (hard : ∀ N : ℕ, ∃ k ≥ N, ∃ m w t, FitsBoth k m w t ∧
      ∀ b < w^(8*k+1), ¬ Packed K (Fin (wireCount m)) m w b) :
    VF K ⊂ VBP K ∧ VBP K ⊂ VP K := by
  apply FiniteObstructions.first_two
  intro N
  obtain ⟨k,hk,m,w,t,fit,no⟩ := hard N
  refine ⟨k,hk,m,w,t,fit,?_⟩
  rintro ⟨b,small,sum⟩
  have pos : 0 < w := (Nat.zero_le _).trans_lt fit.tall
  exact no b small (pack pos sum (dup fun _ => ⟨0,pos⟩))

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
