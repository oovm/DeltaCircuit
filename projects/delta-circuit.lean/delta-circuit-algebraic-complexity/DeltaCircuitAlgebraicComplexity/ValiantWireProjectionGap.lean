import DeltaCircuitAlgebraicComplexity.ValiantWireTwoCrossings

/-! A two-wire list on which the projection inequalities hold for
every reorientation, every subset and every choice of factor order.
The joint test still rules out every possible assignment of factors. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

namespace TwoWireExample

variable {K : Type} [Field K] {w : ℕ}

/-- One copy of each pairing for every letter. A global swap of factors
does not affect the test: the order is chosen separately per product. -/
def turns (s : Bool → Bool) (i : Fin w × Bool) (e : Bool) :=
  if i.2 && e then !(s e) else s e

def cuts (s : Bool → Bool) (i : Fin w × Bool) : Ends Bool Bool :=
  (turns s i,fun e => !(turns s i e))

theorem mismatch (s : Bool → Bool) (i : Fin w × Bool) (J : Finset Bool) (r : Bool) :
    leaks J (cuts s i) r = 2 * (J.filter fun e => turns s i e ≠ r).card := by
  have left : wrong J (cuts s i).1 (!r) = J.filter fun e => turns s i e ≠ r := by
    ext e
    cases r <;> simp [wrong,cuts]
  have right : wrong J (cuts s i).2 r = J.filter fun e => turns s i e ≠ r := by
    ext e
    cases r <;> simp [wrong,cuts]
  rw [leaks,left,right,two_mul]

theorem projection_pass (s : Bool → Bool) (J : Finset Bool)
    (rev : Fin w × Bool → Bool) (pos : 0 < w) :
    w ^ J.card ≤ ∑ i : Fin w × Bool, w ^ leaks J (cuts s i) (rev i) := by
  by_cases small : J.card ≤ 1
  · have one : (∑ _i : Fin w × Bool, 1) ≤
        ∑ i : Fin w × Bool, w ^ leaks J (cuts s i) (rev i) :=
      sum_le_sum fun i _ => Nat.one_le_pow _ _ pos
    refine (Nat.pow_le_pow_right pos small).trans ?_
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,smul_eq_mul,mul_one,pow_one] at one ⊢
    omega
  · have full : J = univ := eq_univ_of_card J (by
      have ub := card_le_univ J
      rw [Fintype.card_bool] at ub ⊢
      omega)
    let i : Fin w × Bool := (⟨0,pos⟩,decide (s false = s true))
    have diff : turns s i false ≠ turns s i true := by
      cases h : s false <;> cases g : s true <;> simp [turns,i,h,g]
    have witness : (J.filter fun e => turns s i e ≠ rev i).Nonempty := by
      by_cases z : turns s i false = rev i
      · exact ⟨true,mem_filter.mpr ⟨full.symm ▸ mem_univ _,fun h => diff (z.trans h.symm)⟩⟩
      · exact ⟨false,mem_filter.mpr ⟨full.symm ▸ mem_univ _,z⟩⟩
    refine le_trans ?_ (single_le_sum (f := fun j => w ^ leaks J (cuts s j) (rev j))
      (fun _ _ => Nat.zero_le _) (mem_univ i))
    apply Nat.pow_le_pow_right pos
    rw [mismatch]
    have ub := card_le_univ J
    rw [Fintype.card_bool] at ub
    have lo := card_pos.mpr witness
    omega

theorem impossible (s : Bool → Bool) (o : Input Bool w) (big : 35 ≤ w) :
    ¬ Realizes K (cuts (w := w) s) o :=
  no_double_budget (turns (w := w) s) big (by simp [mul_comm])

end TwoWireExample
end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
