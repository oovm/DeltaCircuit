import DeltaCircuitInteractive.PCPViewPair

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset

/-- Each row may have its own radix, including zero. -/
def rowIndex : ∀ {n : ℕ} (r : Fin n → ℕ), ((i : Fin n) → Fin (r i)) ≃ Fin (∏ i, r i)
  | 0, r => (Equiv.ofUnique _ (Fin 1)).trans (finCongr (by simp))
  | n+1, r =>
    (Fin.consEquiv (fun i => Fin (r i))).symm.trans
      ((Equiv.prodCongr (Equiv.refl _) (rowIndex (n := n) (fun i => r i.succ))).trans
        (finProdFinEquiv.trans (finCongr (Fin.prod_univ_succ r).symm)))

/-- A row is a base-q numeral indexed by port strings of one length. -/
def reportIndex (d q t : ℕ) : Report d q t ≃ Fin (Fintype.card (Report d q t)) :=
  (Equiv.piCongrRight (fun i : Fin (3*t) =>
    (Equiv.arrowCongr (@finFunctionFinEquiv d i.val) (Equiv.refl (Fin q))).trans
      finFunctionFinEquiv)).trans
    ((rowIndex (fun i : Fin (3*t) => q^(d^i.val))).trans (finCongr (report_size d q t).symm))

theorem read_index {d q t : ℕ} (r : Report d q t) (i : Fin (3*t)) (w : Fin i.val → Fin d) :
    (reportIndex d q t).symm (reportIndex d q t r) i w = r i w := by
  rw [Equiv.symm_apply_apply]

def sampleIndex (d t : ℕ) : Sample d t ≃ Fin (2*t * d^(3*t)) :=
  (Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv).trans finProdFinEquiv

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
