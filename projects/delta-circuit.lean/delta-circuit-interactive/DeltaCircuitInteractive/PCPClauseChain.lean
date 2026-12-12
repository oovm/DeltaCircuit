import DeltaCircuitInteractive.PCPThreeCNF

namespace DeltaCircuit.Interactive.PCP.ThreeCNF

open Hadamard Hadamard.Alphabet BLR Finset

variable {A R : Type} {k : ℕ}

abbrev Var (A R : Type) (k : ℕ) := A ⊕ (R × Cube k × Fin (k+1))
abbrev Slot (k : ℕ) := Bool ⊕ Fin k
abbrev Row (R : Type) (k : ℕ) := R × Cube k × Slot k

def aux (r : R) (b : Cube k) (i : Fin (k+1)) : Var A R k := .inr (r,b,i)

def original (w : Var A R k → Bool) (a : A) := w (.inl a)

def answers (V : View A k) (w : A → Bool) : Cube k := fun i => w (V.addr i)

variable (F : R → View A k)

/-- The first clause initializes a rejected pattern, the last rules out
a complete match. Each intermediate clause propagates one implication. -/
def compile : Formula (Var A R k) (Row R k) := fun z =>
  let r := z.1
  let b := z.2.1
  match z.2.2 with
  | .inl false => unitClause (aux r b 0) (!(F r).check b)
  | .inl true => unitClause (aux r b (Fin.last k)) false
  | .inr i => ⟨⟨aux r b i.castSucc, false⟩, ⟨.inl ((F r).addr i), !b i⟩, ⟨aux r b i.succ, true⟩⟩

theorem force (w : Var A R k → Bool) (r : R) (b : Cube k)
    (all : ∀ j, (compile F (r,b,j)).holds w = true)
    (bad : (F r).check b = false) (matchAll : answers (F r) (original w) = b) : False := by
  have on (i : Fin (k+1)) : w (aux r b i) = true := by
    induction i using Fin.induction with
    | zero =>
      have h := all (.inl false)
      simpa [compile, unit_holds, bad] using h
    | succ i ih =>
      have h := all (.inr i)
      have eq : w (.inl ((F r).addr i)) = b i := congrFun matchAll i
      simpa [compile, Triple.holds, ih, eq] using h
  have last := all (.inl true)
  simp [compile, unit_holds, on] at last

theorem row_lower (w : Var A R k → Bool) (r : R) :
    bit (!View.accepts F (original w) r) ≤
      weight (fun z : Cube k × Slot k => !(compile F (r,z)).holds w) := by
  let b := answers (F r) (original w)
  change bit (!(F r).check b) ≤ _
  cases h : (F r).check b with
  | true => exact Nat.zero_le _
  | false =>
    obtain ⟨j,hj⟩ := not_forall.mp (fun all => force F w r b all h rfl)
    refine le_trans ?_ (single_le_sum
      (f := fun z : Cube k × Slot k => bit (!(compile F (r,z)).holds w))
      (fun _ _ => Nat.zero_le _) (mem_univ (b,j)))
    simp [bit, hj]

end DeltaCircuit.Interactive.PCP.ThreeCNF
