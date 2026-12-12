import DeltaCircuitAlgebraicComplexity.ValiantCutCapacity

/-! A common experiment for every cut of a matrix chain. Only edges
whose endpoints have different owners carry variable states. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain
open Mixed

variable {Q : Type}

theorem wires_range (e : ℕ → Q × Q) (d : ℕ) (a b : Q) :
    wires e (List.range (d+1)) a b ↔
      (e 0).2 = b ∧ (e d).1 = a ∧ ∀ i < d, (e (i+1)).2 = (e i).1 := by
  induction d generalizing e b with
  | zero => simp [List.range_succ, wires, eq_comm]
  | succ d ih =>
    rw [List.range_succ_eq_map, wires, shift_wires, ih]
    constructor
    · rintro ⟨first, next, last, tail⟩
      refine ⟨first, last, ?_⟩
      rintro (_ | i) hi
      · exact next
      · exact tail i (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨first, last, all⟩
      exact ⟨first, all 0 (Nat.succ_pos _), last, fun i hi => all _ (Nat.succ_lt_succ hi)⟩

def boundary (c : ℕ → Bool) (d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun i => c i ≠ c (i+1))

abbrev CutWord (Q : Type) (c : ℕ → Bool) (d : ℕ) := ↥(boundary c d) → Q

variable {c : ℕ → Bool} {d : ℕ}

def state (a : Q) (w : CutWord Q c d) (i : ℕ) : Q :=
  if h : i ∈ boundary c d then w ⟨i,h⟩ else a

def probe (a b : Q) (x y : CutWord Q c d) (i : ℕ) : Q × Q :=
  let w := if c i then y else x
  (state a w i, if i = 0 then b else state a w (i-1))

theorem probe_local (a b : Q) (c : ℕ → Bool) (d : ℕ) :
    Profile.Local c (probe (c := c) (d := d) a b) := by
  intro i
  constructor <;> intro h x y z <;> simp [probe, h]

theorem probe_match (a b : Q) (x y : CutWord Q c d) :
    wires (probe a b x y) (List.range (d+1)) a b ↔ x = y := by
  rw [wires_range]
  constructor
  · rintro ⟨_, _, links⟩
    funext i
    obtain ⟨i, hi⟩ := i
    obtain ⟨lt, diff⟩ := Finset.mem_filter.mp hi
    have eq := links i (Finset.mem_range.mp lt)
    cases h : c i <;> cases k : c (i+1) <;>
      simp [probe, state, hi, h, k] at diff eq ⊢ <;> first | exact eq | exact eq.symm
  · rintro rfl
    have last : d ∉ boundary c d := by simp [boundary]
    simp [probe, state, last]

open scoped Classical in
theorem probe_identity (K : Type) [Field K] (a b : Q) (x y : CutWord Q c d) :
    target K (List.range (d+1)) a b (probe a b x y) = if x = y then 1 else 0 := by
  simp [target, probe_match]

theorem all_cuts [Fintype Q] {K : Type} [Field K] {h : ℕ} (a b : Q) (d : ℕ)
    (gs : List (Group ℕ Q K))
    (ok : ∀ g ∈ gs, AdmissibleGroup (List.range (d+1)) h g.tree)
    (eq : ∀ z, target K (List.range (d+1)) a b z =
      (gs.map fun g => g.table (List.range (d+1)) z).sum) (c : ℕ → Bool) :
    Fintype.card Q ^ (boundary c d).card ≤ capacity c gs := by
  classical
  have bound := cut_lower List.nodup_range (probe_local a b c d)
    (fun _ => a) (fun x y => by
      rw [probe_identity K a b x y]
      by_cases hxy : x = y <;> simp [hxy]) gs ok eq
  simpa [CutWord, Fintype.card_fun] using bound

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain
