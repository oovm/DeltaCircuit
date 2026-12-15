import DeltaCircuitAlgebraicComplexity.ValiantWireDualFunctional
import DeltaCircuitAlgebraicComplexity.ValiantWireDualScale

/-! A sufficient obstruction for both polynomial models with one
common linear test and the complete original cut budget. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset
open scoped Classical

variable {K J D : Type} [Field K] [Fintype J] [Fintype D] {m k w v L p b : ℕ}

def Joint (K J D : Type) [Field K] [Fintype J] [Fintype D]
    (time : J → ℕ) (m b v L p : ℕ) : Prop :=
  ∃ (n : ℕ) (_ : v ≤ n) (H : Type) (_ : Fintype H)
    (a : H → Ends (J × D) Bool) (F : H → Ends (J × D) (Fin (n*L)) → K),
    Fintype.card H = cutTypes (J × D) m ∧ (∀ i, m ≤ crossings (a i)) ∧
    (∀ z, agree K z = ∑ i, F i z) ∧ (∑ i, cutRank (a i) (F i)) ≤ b ∧
    ∃ φ : (H → K) →ₗ[K] K, Detects time n (b * v ^ p) F φ

theorem joint (h : WireSum K (J × D) m w b) (time : J → ℕ) (pos : 0 < v) (grow : 0 < L)
    (small : cutTypes (J × D) m * (b * v ^ p) < v ^ Fintype.card D)
    (room : v * L ^ cutTypes (J × D) m ≤ w) : Joint K J D time m b v L p := by
  obtain ⟨H,fh,a,F,size,wide,eq,cap⟩ := h.counted
  obtain ⟨k,_,e,φ,high⟩ := functional time (b * v ^ p) F eq pos grow
    (by rw [size]; exact small) (by rw [size]; exact room)
  have finish (q : ℕ) (hq : q = v * L ^ k * L) (u : Probe (J × D) K q w)
      (survive : Detects time (v * L ^ k) (b * v ^ p) (fun i => u.run (F i)) φ) :
      Joint K J D time m b v L p := by
    subst q
    exact ⟨v * L ^ k,Nat.le_mul_of_pos_right _ (pow_pos grow _),H,fh,a,
      fun j => u.run (F j),size,wide,u.exact_sum F eq,
      (sum_le_sum fun j _ => u.rank (a j) (F j)).trans cap,φ,survive⟩
  exact finish _ (by rw [pow_succ,mul_assoc]) e high

theorem Joint.core {time : J → ℕ} (h : Joint K J D time m b v L p) :
    Core K J D time m b v L p := by
  obtain ⟨n,le,H,fh,a,F,size,wide,eq,cap,φ,test⟩ := h
  obtain ⟨i,high⟩ := test.pivot
  have raw := high 0 (map_zero _)
  rw [map_zero,add_zero] at raw
  have bound : cutRank (a i) (F i) ≤ b :=
    (single_le_sum (f := fun j => cutRank (a j) (F j)) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans cap
  refine ⟨n,le,H,fh,a,F,size,wide,eq,cap,i,fun g r j s B read => ?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ bound) (raw g r j s B read)

/-- A factor for all cut types fits in one additional exponent of the
final alphabet. It is fixed before that alphabet is chosen. -/
theorem joint_first_two (hard : ∀ N : ℕ, ∃ k ≥ N, ∃ m ≥ 8*k+1,
    ∃ (J D : Type) (_ : Fintype J) (_ : Fintype D) (time : J → ℕ)
      (_ : Fin (wireCount m) ↪ J × D) (p L V : ℕ),
      0 < L ∧ 8*k+1+p+2 ≤ Fintype.card D ∧
      ∀ v > V, ∀ b < v^(8*k+2), ¬ Joint K J D time m b v L p) :
    VF K ⊂ VBP K ∧ VBP K ⊂ VP K := by
  apply FiniteObstructions.first_two
  intro N
  obtain ⟨k,hk,m,hm,T,U,ft,fu,time,e,p,L,V,grow,width,no⟩ := hard N
  let C := reserve T U m L
  let R := max V (cutTypes (T × U) m)
  obtain ⟨w,hw,t,fit⟩ := common_scale hm (R^(8*k+2) + ((2*C)^(8*k+1)+1)*C)
  refine ⟨k,hk,m,w,t,fit,fun h => ?_⟩
  have pos : 0 < C := pow_pos grow _
  have large : ((2*C)^(8*k+1)+1)*C ≤ w := by omega
  obtain ⟨v,hv,room,gap⟩ := inner_scale _ _ 0 _ pos large
  have bound : w^(8*k+1) < v^(8*k+2) := by simpa using gap
  have more : R < v := by
    by_contra! hh
    have start : R^(8*k+2) ≤ w := by omega
    exact (not_lt_of_ge ((Nat.pow_le_pow_left hh _).trans
      (start.trans (Nat.le_self_pow (by omega) w)))) bound
  obtain ⟨b,small,sum⟩ := h
  have low := small.trans bound
  refine no v ((le_max_left _ _).trans_lt more) b low (joint (sum.pad e) time hv grow ?_ room)
  calc
    cutTypes (T × U) m * (b * v^p) ≤ v * (b * v^p) :=
      Nat.mul_le_mul_right _ ((le_max_right _ _).trans more.le)
    _ < v * (v^(8*k+2) * v^p) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right low (pow_pos hv p)) hv
    _ = v^(8*k+2+p+1) := by rw [← pow_add,pow_succ,mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right hv (by omega)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
