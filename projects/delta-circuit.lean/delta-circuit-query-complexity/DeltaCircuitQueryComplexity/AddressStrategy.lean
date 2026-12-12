import DeltaCircuitQueryComplexity.AddressResponse
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

namespace DeltaCircuit.QueryComplexity

open DeltaCircuit.Budget DeltaCircuit.Probe

namespace Address

variable {n : ℕ} {Q : Type} {answer : Q → Input n → Bool}

structure Coordinates (answer : Q → Input n → Bool) where
  addr : Fin n → Q
  cell : Word n → Q
  readAddr : ∀ i x, answer (addr i) x = x.1 i
  readCell : ∀ j x, answer (cell j) x = x.2 j

theorem adaptive_upper (C : Coordinates answer) : Computes answer lookup (n+1) := by
  classical
  let tape := (List.finRange n).map C.addr
  let hist (x : Input n) := tape.map (fun q => answer q x)
  have recovers : ∀ x y, hist x = hist y → x.1 = y.1 := by
    intro x y eq
    funext i
    have h := List.map_inj_left.mp (show tape.map (fun q => answer q x) =
      tape.map (fun q => answer q y) from eq) (C.addr i) (List.mem_map.mpr ⟨i, by simp, rfl⟩)
    simpa only [C.readAddr] using h
  let choose (l : List Bool) : Q := if e : ∃ x, hist x = l then C.cell e.choose.1
    else C.cell (fun _ => false)
  have ok (x : Input n) : choose (hist x) = C.cell x.1 := by
    have e : ∃ y, hist y = hist x := ⟨x, rfl⟩
    exact (dite_eq_left e).trans (congrArg C.cell (recovers _ _ e.choose_spec))
  have last : Ask answer hist 1 (fun x => lookup x :: hist x) := by
    refine ⟨rfl, choose, fun x => ?_⟩
    rw [ok, C.readCell]
    rfl
  exact ⟨_, _, (fixed_run answer tape).extend last, ⟨fun l => l.headD false, fun _ => rfl⟩,
    by simp [tape]⟩

theorem fixed_upper (C : Coordinates answer) : Fixed answer lookup (n + 2^n) := by
  classical
  have size : Fintype.card (Fin n ⊕ Word n) = n + 2^n := by simp [Word]
  let e := Fintype.equivFinOfCardEq size
  refine ⟨_, le_rfl, fun i => Sum.elim C.addr C.cell (e.symm i), ?_⟩
  intro x y h
  have addr : x.1 = y.1 := by
    funext i
    simpa [C.readAddr] using h (e (.inl i))
  unfold lookup
  rw [addr]
  simpa [C.readCell] using h (e (.inr y.1))

theorem fixed_iff (C : Coordinates answer) (stable : Stable answer shift) (b : ℕ) :
    Fixed answer lookup b ↔ n + 2^n ≤ b := by
  refine ⟨fixed_lower stable, fun le => ?_⟩
  obtain ⟨m, hm, qs, ok⟩ := fixed_upper C
  exact ⟨m, hm.trans le, qs, ok⟩

end Address

end DeltaCircuit.QueryComplexity
