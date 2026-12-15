import DeltaCircuitAlgebraicComplexity.ValiantWireDualDescent
import DeltaCircuitAlgebraicComplexity.ValiantWireStableWitness

/-! Keep the other summands and their joint identity at the outer scale.
A hard summand cannot be a small crossed family even modulo an arbitrary
remainder that is cheap on just one scheduled read. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset
open scoped Classical

variable {K J D E I : Type} [Field K] [Fintype J] [Fintype D] [Fintype I]
  {time : J → ℕ} {m b n v w L p : ℕ}

def Survives (time : J → ℕ) (n b : ℕ) (F : Ends (J × D) (Fin w) → K) : Prop :=
  ∀ g : Probe (J × D) K n w, ∀ r j s B, ReadAt time r j s B → b < cutRank r (g.run F)

theorem compress_add (i : E) (le : v ≤ w) (P : Pair K v w)
    (F G : Ends E (Fin w) → K) :
    compress i le P (F + G) = compress i le P F + compress i le P G := by
  funext z
  simp only [Pi.add_apply,formula,mul_add,sum_add_distrib]

theorem Survives.remainder {F G R : Ends (J × D) (Fin w) → K}
    (high : Survives time n b F) {T : Type} [Fintype T] {i : J × D}
    (eq : F = G + R) (bad : Wrong i w K T G) (room : (Fintype.card T + 1) * n ≤ w)
    {r j s B} (read : ReadAt time r j s B) : b < cutRank r R := by
  have le : n ≤ w := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans room
  obtain ⟨P,h⟩ := remove bad le room
  have pay := high (.pair i le P) r j s B read
  change b < cutRank r (compress i le P F) at pay
  rw [eq,compress_add,h,zero_add] at pay
  exact pay.trans_le (monotone _ _ _ _ _)

theorem Survives.not_wrong [Nonempty J] {F : Ends (J × D) (Fin w) → K}
    (high : Survives time n b F) {T : Type} [Fintype T] {i : J × D}
    (room : (Fintype.card T + 1) * n ≤ w) : ¬ Wrong i w K T F := by
  intro bad
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  let r : Ends (J × D) Bool := (fun _ => false,fun e => decide (e.1 = j))
  have legal : ReadAt time r j true (fun k => k = j) := by
    constructor
    · simp [r]
    · simp [r]
    · exact fun _ h => .inl h
    · rfl
  have h := high.remainder (add_zero F).symm bad room legal
  have z : cutRank r (0 : Ends (J × D) (Fin w) → K) ≤ 0 := cutRank_le Separated.zero
  exact Nat.not_lt_zero _ (h.trans_le z)

/-- The entire decomposition at the chosen outer scale, with its actual
rank budget. The distinguished index is fixed before all inner probes. -/
def Core (K J D : Type) [Field K] [Fintype J] [Fintype D]
    (time : J → ℕ) (m b v L p : ℕ) : Prop :=
  ∃ (n : ℕ) (_ : v ≤ n) (H : Type) (_ : Fintype H)
    (a : H → Ends (J × D) Bool) (F : H → Ends (J × D) (Fin (n*L)) → K),
    Fintype.card H = cutTypes (J × D) m ∧ (∀ i, m ≤ crossings (a i)) ∧
    (∀ z, agree K z = ∑ i, F i z) ∧ (∑ i, cutRank (a i) (F i)) ≤ b ∧
    ∃ i, Survives time n (cutRank (a i) (F i) * v ^ p) (F i)

theorem core (h : WireSum K (J × D) m w b) (time : J → ℕ) (pos : 0 < v) (grow : 0 < L)
    (small : b * v ^ p < v ^ Fintype.card D)
    (room : v * L ^ cutTypes (J × D) m ≤ w) : Core K J D time m b v L p := by
  obtain ⟨H,fh,a,F,size,wide,eq,cap⟩ := h.counted
  have budget : ∑ i, cutRank (a i) (F i) * v ^ p < v ^ Fintype.card D := by
    rw [← sum_mul]
    exact (Nat.mul_le_mul_right _ cap).trans_lt small
  obtain ⟨i,k,_,e,high⟩ := robust time F eq _ pos budget
    (L := L) (by rw [size]; exact room)
  have finish (q : ℕ) (hq : q = v * L ^ k * L) (u : Probe (J × D) K q w)
      (survive : Survives time (v * L ^ k) (cutRank (a i) (F i) * v ^ p) (u.run (F i))) :
      Core K J D time m b v L p := by
    subst q
    refine ⟨v * L ^ k,Nat.le_mul_of_pos_right _ (pow_pos grow _),H,fh,a,
      fun j => u.run (F j),size,wide,u.exact_sum F eq,?_,i,?_⟩
    · exact (sum_le_sum fun j _ => u.rank (a j) (F j)).trans cap
    · intro g r j s B read
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (u.rank (a i) (F i)))
        (survive g r j s B read)
  exact finish _ (by rw [pow_succ,mul_assoc]) e high

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
