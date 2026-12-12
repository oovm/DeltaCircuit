import DeltaCircuitInteractive.PCPMaskedSoundness

namespace DeltaCircuit.Interactive.PCP.Hadamard

open BLR

variable {n m d : ℕ}

theorem parity_swap (x y : Cube n) : parity x y = parity y x := by
  apply sign_injective
  rw [sign_parity, sign_parity, character_comm]

theorem mix_add (A B : Fin n → Cube d) (u : Cube n) :
    mix (fun i => shift (A i) (B i)) u = shift (mix A u) (mix B u) := by
  funext j
  change parity (shift (fun i => A i j) (fun i => B i j)) u =
    (parity (fun i => A i j) u != parity (fun i => B i j) u)
  rw [parity_swap _ u, parity_linear, parity_swap u, parity_swap u]

/-- Addresses are vectors of coefficients. Products need not occupy
separate positions when some of them are already identified. -/
structure System (d n m : ℕ) where
  variableAt : Fin n → Cube d
  productAt : Fin n → Fin n → Cube d
  row : Fin m → Cube d
  rhs : Cube m

namespace System

variable (S : System d n m) (g : Cube d → Bool)

def Valid : Prop :=
  (∀ i, g (S.row i) = S.rhs i) ∧
  ∀ i j, g (S.productAt i j) = (g (S.variableAt i) && g (S.variableAt j))

def Sat : Prop := ∃ g, Linear g ∧ S.Valid g

def tensor (u v : Cube n) : Cube d := mix (fun i => mix (S.productAt i) v) u

def eqError (r : Cube m) : Bool := g (mix S.row r) != parity S.rhs r

def prodError (u v : Cube n) : Bool :=
  g (S.tensor u v) != (g (mix S.variableAt u) && g (mix S.variableAt v))

theorem eq_linear (hg : Linear g) : Linear (S.eqError g) := by
  intro x y
  simp only [eqError, mix_shift, hg _ _, parity_linear _ _ _]
  generalize g (mix S.row x) = a, g (mix S.row y) = b, parity S.rhs x = c, parity S.rhs y = e
  cases a <;> cases b <;> cases c <;> cases e <;> decide

private theorem distribute (x y a b k : Bool) :
    ((x != y) != ((a != b) && k)) = ((x != (a && k)) != (y != (b && k))) := by
  cases x <;> cases y <;> cases a <;> cases b <;> cases k <;> decide

theorem prod_left (hg : Linear g) (v : Cube n) : Linear (fun u => S.prodError g u v) := by
  intro x y
  simp only [prodError, tensor, mix_shift, hg _ _]
  exact distribute _ _ _ _ _

theorem prod_right (hg : Linear g) (u : Cube n) : Linear (S.prodError g u) := by
  intro x y
  have eq : S.tensor u (shift x y) = shift (S.tensor u x) (S.tensor u y) := by
    simp only [tensor, mix_shift, mix_add]
  simp only [prodError, eq, mix_shift, hg _ _]
  rw [Bool.and_comm (g (mix S.variableAt u)), Bool.and_comm (g (mix S.variableAt u)),
    Bool.and_comm (g (mix S.variableAt u))]
  exact distribute _ _ _ _ _

theorem eq_unit (i : Fin m) :
    S.eqError g (unitMask i) = (g (S.row i) != S.rhs i) := by
  rw [eqError, mix_unit, parity_unit]

theorem prod_unit (i j : Fin n) :
    S.prodError g (unitMask i) (unitMask j) =
      (g (S.productAt i j) != (g (S.variableAt i) && g (S.variableAt j))) := by
  simp only [prodError, tensor, mix_unit]

end System

end DeltaCircuit.Interactive.PCP.Hadamard
