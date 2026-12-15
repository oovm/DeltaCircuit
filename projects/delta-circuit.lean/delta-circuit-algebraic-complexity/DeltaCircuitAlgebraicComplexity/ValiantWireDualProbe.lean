import DeltaCircuitAlgebraicComplexity.ValiantWireDualFamily

/-! A probe acts on the whole decomposition, not on separately chosen
terms. Its syntax records a finite sequence of legal endpoint operations. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset
open scoped Classical

inductive Probe (E K : Type) [Field K] : ℕ → ℕ → Type where
  | box {v w : ℕ} (e : Box.Map E v w) : Probe E K v w
  | pair {v w : ℕ} (i : E) (le : v ≤ w) (P : Pair K v w) : Probe E K v w
  | seq {u v w : ℕ} (a : Probe E K v w) (b : Probe E K u v) : Probe E K u w

namespace Probe
variable {E K I : Type} [Field K] [Fintype I] {v w : ℕ}

def run : ∀ {n m}, Probe E K n m → (Ends E (Fin m) → K) → Ends E (Fin n) → K
  | _, _, .box e, F => Box.pull e F
  | _, _, .pair i le P, F => compress i le P F
  | _, _, .seq a b, F => b.run (a.run F)

theorem exact_sum (p : Probe E K v w) (F : I → Ends E (Fin w) → K)
    (eq : ∀ z, agree K z = ∑ i, F i z) :
    ∀ z, agree K z = ∑ i, p.run (F i) z := by
  induction p with
  | box e => exact Box.total F eq e
  | pair i le P => exact total i le P F eq
  | seq a b ha hb => exact hb _ (ha F eq)

theorem rank [Fintype E] (p : Probe E K v w) (a : Ends E Bool)
    (F : Ends E (Fin w) → K) : cutRank a (p.run F) ≤ cutRank a F := by
  induction p with
  | box e => exact Box.monotone e a F
  | pair i le P => exact monotone i le P a F
  | seq g h hg hh => exact (hh _).trans (hg F)

/-- A small family of wrong partners can be annihilated in a single step. -/
theorem erase {T : Type} [Fintype T] {i : E} {G : Ends E (Fin w) → K}
    (bad : Wrong i w K T G) (room : (Fintype.card T + 1) * v ≤ w) :
    ∃ p : Probe E K v w, p.run G = 0 := by
  have le : v ≤ w := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans room
  obtain ⟨P,h⟩ := remove bad le room
  exact ⟨.pair i le P,h⟩

end Probe
end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
