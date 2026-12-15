import DeltaCircuitAlgebraicComplexity.ValiantCrossLinearGap

/-! Charge both samples at an input where a direction is lost, using a uniform lower bound on every direction. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I] {u v h : ℕ}

namespace Scheme

/-- A rank floor must hold in every choice of paired bases and over
any extension field, including the one supplied by the product ring. -/
def UniformFloor (I Q R S : Type) [Fintype Q] [DecidableEq Q] [Fintype R] [Fintype S]
    (h : ℕ) : Prop :=
  ∀ {E : Type} [Field E], ∀ Y : Scheme E I Q R S, ∀ i, h ≤ (Y.D i).rank

theorem cost_of_missing (X : Scheme K I Q R S) (a : I)
    (left : UniformFloor I Q S R h) (right : UniformFloor I Q R S h)
    (miss : (X.D a).rank < Fintype.card Q) :
    Fintype.card I + 2*h ≤ Fintype.card R + Fintype.card S + 2 := by
  obtain ⟨x,nz,kill⟩ := missed_input (X.D a) miss
  have cap := X.sample_at_kernel a x kill
  have high := left X.dual.swap a
  simp only [dual,swap,rank_transpose] at high
  have sr := (right X a).trans (rank_le_card_height _)
  by_cases b : Fintype.card I ≤ (sample X.B x).rank
  · omega
  obtain ⟨w,nw,hw⟩ := missed_input (sample X.B x) (lt_of_not_ge b)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nw
  obtain ⟨Z,eq⟩ := X.dual.place_direction w j hj
  have lower := right Z j
  rw [eq] at lower
  simp only [dual,← transpose_smul,← transpose_sum,rank_transpose] at lower
  have c := X.cancel_sample w x hw
  have d := X.sample_floor x nz
  omega

theorem output_of_floor (X : Scheme K I Q R S) (a : I) (b : Q)
    (left : UniformFloor I Q S R h) (right : UniformFloor I Q R S h)
    (cheap : Fintype.card R + Fintype.card S + 2 < Fintype.card I + 2*h) :
    Fintype.card I + Fintype.card Q - 1 ≤ Fintype.card S := by
  by_contra! few
  obtain ⟨E,inst,f,w,x,hw,hx,zero⟩ := Bilinear.zero_pair X.D a b few
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  obtain ⟨Y,eq⟩ := (X.extend f).place_direction w j hj
  have kill : Y.D j *ᵥ x = 0 := by rw [eq]; exact zero
  have miss : (Y.D j).rank < Fintype.card Q := by
    obtain ⟨n,T,L,hn,_,_,fix⟩ := kernel_split (Y.D j)
    by_contra! full
    have e : n = 0 := by omega
    subst n
    apply hx
    rw [← fix x kill,← mulVec_mulVec]
    have z : L *ᵥ x = 0 := by ext i; exact Fin.elim0 i
    rw [z,mulVec_zero]
  exact (not_le_of_gt cheap) (Y.cost_of_missing j left right miss)

theorem cost_of_floor (X : Scheme K I Q R S) (hi : 0 < Fintype.card I)
    (hq : 0 < Fintype.card Q) (small : h ≤ Fintype.card Q)
    (left : UniformFloor I Q S R h) (right : UniformFloor I Q R S h) :
    Fintype.card I + 2*h ≤ Fintype.card R + Fintype.card S + 2 := by
  by_contra! cheap
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hi
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp hq
  have s := X.output_of_floor a b left right cheap
  have r := X.swap.output_of_floor a b right left (by omega)
  omega

end Scheme

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
