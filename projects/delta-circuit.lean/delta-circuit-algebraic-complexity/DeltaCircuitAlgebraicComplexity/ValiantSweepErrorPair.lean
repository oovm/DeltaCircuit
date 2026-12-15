import DeltaCircuitAlgebraicComplexity.ValiantSweepAlignedWindow
import DeltaCircuitAlgebraicComplexity.ValiantSweepWindowPattern

/-! A correction at one freely chosen index makes the proxies sum to
zero. The native sum then survives on the diagonal of the errors. Two
errors must meet on many wrong inputs with exactly the same fault set. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {I W K : Type} [Field K] [Fintype I] {d b p v r : ℕ} {c : Side}
  {H V : I → Ports W d → K} {A : I → Finset (Fin d)}

def balance (V : I → Ports W d → K) (skip i : I) (z : Ports W d) :=
  V i z - if i = skip then ∑ j, V j z else 0

theorem balance_cost (low : ∀ i, Readable c b (V i)) (skip i : I) :
    Readable c (b + Fintype.card I*b) (balance V skip i) := by
  unfold balance
  by_cases same : i = skip
  · simpa only [same,ite_true] using read_minus (low i) (read_total low)
  · simpa only [ite_eq_right same,sub_zero] using
      read_raise (low i) (Nat.le_add_right b (Fintype.card I*b))

theorem balance_zero (V : I → Ports W d → K) (skip : I) (z : Ports W d) :
    ∑ i, balance V skip i z = 0 := by
  simp [balance,sum_sub_distrib]

variable [Fintype W]

theorem error_anchor (rich : Fintype.card W^d < 2*(live line (fun z => ∑ i, H i z)).card)
    (skip : I) (V : I → Ports W d → K) :
    ∃ i, Fintype.card W^d < 2*Fintype.card I*(live line (H i - balance V skip i)).card := by
  let D := fun i => H i - balance V skip i
  have sub : live line (fun z => ∑ i, H i z) ⊆ univ.biUnion (fun i => live line (D i)) := by
    intro x hx
    have nz : ∑ i, D i (line x) ≠ 0 := by
      simp only [D,Pi.sub_apply,sum_sub_distrib,balance_zero,sub_zero]
      exact (mem_filter.mp hx).2
    obtain ⟨i,hi,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
  by_contra! small
  have cover := (card_le_card sub).trans card_biUnion_le
  have all := sum_le_sum (s := univ) fun i _ => small i
  rw [← mul_sum,sum_const,card_univ,smul_eq_mul,mul_comm 2,mul_assoc] at all
  have nonempty : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨skip⟩
  exact rich.not_ge ((Nat.mul_le_mul_left _ cover).trans (Nat.le_of_mul_le_mul_left all nonempty))

theorem error_pair
    (quiet : ∀ z, Off z → ∑ i, H i z = 0)
    (rich : Fintype.card W^d < 2*(live line (fun z => ∑ i, H i z)).card)
    (native : ∀ i, WindowLow (A i) c b (H i))
    (cross : ∀ i, A i ⊆ across d c) (sz : ∀ i, (A i).card = v)
    (low : ∀ i, Readable c b (V i))
    (cap : b + (b + Fintype.card I*b) ≤ Fintype.card W^p)
    (few : Fintype.card I ≤ Fintype.card W^p) (wide : 32+8*2^d ≤ Fintype.card W)
    (size : 4*p+2+r ≤ v) (skip : I) :
    ∃ i j, j ≠ i ∧ ∃ T ⊆ A i, v ≤ T.card+2*p ∧
      Fintype.card W^(d+r) < (pattern (fun k => H k - balance V skip k) i j T).card := by
  let D := fun k => H k - balance V skip k
  have zero (z) (bad : Off z) : ∑ k, D k z = 0 := by
    simp only [D,Pi.sub_apply,sum_sub_distrib,balance_zero,quiet z bad,sub_zero]
  obtain ⟨i,many⟩ := error_anchor rich skip V
  have cost : WindowLow (A i) c (Fintype.card W^p) (D i) := by
    have sc : WindowLow (A i) c (b + Fintype.card I*b) (balance V skip i) :=
      window_cost _ (balance_cost low skip i)
    obtain ⟨s,le,rep⟩ := (native i).sub sc
    exact ⟨s,le.trans (Nat.mul_le_mul_left _ cap),rep⟩
  have bound := window_scale_of_rank (h := r+1) (cross i) (by rw [sz]; omega)
    cost many few wide
  have cnt : Fintype.card I*2^d*Fintype.card W^(d+r) ≤
      Fintype.card I*Fintype.card W^(d+(r+1)) := by
    rw [← Nat.add_assoc d r 1,pow_succ,← mul_assoc,mul_right_comm (Fintype.card I)]
    exact Nat.mul_le_mul_left _ (by omega : 2^d ≤ Fintype.card W)
  obtain ⟨j,ne,T,inc,large,num⟩ := pattern_partner (f := D) zero (cnt.trans_lt bound)
  rw [sz] at large
  exact ⟨i,j,ne,T,inc,by omega,num⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
