import DeltaCircuitAlgebraicComplexity.ValiantTerminalComparison
import DeltaCircuitAlgebraicComplexity.ValiantChainCut

/-! Split each internal edge into two independently indexed terminals.
Slot i sees only its outgoing left terminal and incoming right terminal.
External states are fixed before the terminal experiment. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal

abbrev Port (d : ℕ) := Fin d × Bool
abbrev Assignment (d : ℕ) (Q : Type) := Port d → Q
abbrev Table (d : ℕ) (Q K : Type) := Assignment d Q → K

variable {d : ℕ} {Q K : Type} [Field K]

def read (a b : Q) (x : Assignment d Q) (i : ℕ) : Q × Q :=
  (if hi : i < d then x (⟨i,hi⟩,false) else a,
    if hi : 0 < i ∧ i ≤ d then x (⟨i-1,by omega⟩,true) else b)

theorem read_edge (a b : Q) (x : Assignment d Q) (e : Fin d) :
    (read a b x e.val).1 = x (e,false) ∧
    (read a b x (e.val+1)).2 = x (e,true) := by
  simp [read, e.isLt, Nat.succ_le_of_lt e.isLt]

theorem read_wires (a b : Q) (x : Assignment d Q) :
    wires (read a b x) (List.range (d+1)) a b ↔
      ∀ e : Fin d, x (e,false) = x (e,true) := by
  rw [wires_range]
  constructor
  · rintro ⟨_, _, links⟩ e
    obtain ⟨l,r⟩ := read_edge a b x e
    exact l.symm.trans ((links _ e.isLt).symm.trans r)
  · intro ok
    refine ⟨by simp [read], by simp [read], fun i hi => ?_⟩
    obtain ⟨l,r⟩ := read_edge a b x ⟨i,hi⟩
    exact r.trans ((ok ⟨i,hi⟩).symm.trans l.symm)

open scoped Classical in
def equality (d : ℕ) (Q K : Type) [Field K] : Table d Q K :=
  fun x => ∏ e : Fin d, if x (e,false) = x (e,true) then 1 else 0

theorem target_eq (K : Type) [Field K] (a b : Q) (x : Assignment d Q) :
    target K (List.range (d+1)) a b (read a b x) = equality d Q K x := by
  classical
  by_cases h : ∀ e : Fin d, x (e,false) = x (e,true)
  · simp [target, read_wires, equality, h]
  have no := h
  push Not at no
  obtain ⟨e, he⟩ := no
  rw [target, ite_eq_right (mt (read_wires a b x).mp h)]
  exact (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he]) :
    equality d Q K x = 0).symm

def expose (d : ℕ) (a b : Q) (g : Group ℕ Q K) : Table d Q K :=
  fun x => g.table (List.range (d+1)) (read a b x)

theorem expose_sum (a b : Q) (gs : List (Group ℕ Q K))
    (eq : ∀ z, target K (List.range (d+1)) a b z =
      (gs.map fun g => g.table (List.range (d+1)) z).sum) :
    (gs.map (expose d a b)).sum = equality d Q K := by
  funext x
  have apply_sum (ls : List (Group ℕ Q K)) :
      (ls.map (expose d a b)).sum x =
        (ls.map fun g => g.table (List.range (d+1)) (read a b x)).sum := by
    induction ls with
    | nil => rfl
    | cons g ls ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]; rfl
  rw [apply_sum, ← eq, target_eq]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal
