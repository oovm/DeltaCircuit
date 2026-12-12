import DeltaCircuitInteractive.PCPExpansionNumbering

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

variable {n : ℕ}

def tableCode (p : Family (Fin n)) : Fin ((n^n)^8) :=
  finFunctionFinEquiv fun i => finFunctionFinEquiv fun x => p i x

theorem tableCode_injective : Function.Injective (@tableCode n) := by
  intro p q h
  have rows := finFunctionFinEquiv.injective h
  funext i
  exact Equiv.ext (congrFun (finFunctionFinEquiv.injective (congrFun rows i)))

def accepts (p : Family (Fin n)) : Bool := by
  exact @decide (CutBound p 16) (by unfold CutBound; infer_instance)

theorem accepts_iff (p : Family (Fin n)) : accepts p = true ↔ CutBound p 16 :=
  by unfold accepts CutBound; exact decide_eq_true_iff

def eligible (n : ℕ) := univ.filter (fun p : Family (Fin n) => accepts p = true)

theorem eligible_nonempty (n : ℕ) : (eligible n).Nonempty := by
  obtain ⟨p, hp⟩ := exists_cut (Fin n)
  exact ⟨p, mem_filter.mpr ⟨mem_univ _, (accepts_iff p).mpr hp⟩⟩

/-- A computable reference generator. It enumerates all permutation
tuples; the candidate count is not a polynomial time bound. -/
def search : Generator := fun n =>
  letI := LinearOrder.lift' (@tableCode n) tableCode_injective
  (eligible n).min' (eligible_nonempty n)

theorem search_valid : Valid search := by
  intro n
  let _ := LinearOrder.lift' (@tableCode n) tableCode_injective
  exact (accepts_iff _).mp (mem_filter.mp (min'_mem (eligible n) (eligible_nonempty n))).2

theorem search_space (n : ℕ) :
    Fintype.card (Family (Fin n)) = (n.factorial)^8 ∧
      Fintype.card (Fin n → Bool) = 2^n := by
  simp only [Family, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_bool,
    and_self]

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
