import DeltaCircuitInteractive.PCPBlockDistance
import Mathlib.Data.Fintype.Sum

namespace DeltaCircuit.Interactive.PCP.Hadamard.Composition

open BLR Finset

variable {A R : Type} {d n m k : ℕ}

abbrev Address (A R : Type) (d : ℕ) := A ⊕ (R × Cube d)
abbrev Tapes (R : Type) (d n m k : ℕ) := R × Fin k × System.Tapes d n m

def shared (p : Address A R d → Bool) (a : A) := p (.inl a)
def localTable (p : Address A R d → Bool) (r : R) (v : Cube d) := p (.inr (r,v))

def queries (B : R → Block A d n m k) (s : Tapes R d n m k) : List (Address A R d) :=
  let D := B s.1
  let i := s.2.1
  let Q := D.sys.trial s.2.2.1
  let z := s.2.2.2.1
  let t := s.2.2.2.2
  let atLocal := fun v => (Sum.inr (s.1, v) : Address A R d)
  [atLocal z, atLocal t, atLocal (shift z t), atLocal (shift z Q.a),
    atLocal (shift z Q.b), atLocal (shift z Q.c), atLocal (shift z Q.e),
    atLocal (shift z (D.form i)), .inl (D.addr i)]

/-- Each block has its own auxiliary proof, but no private copy of the
shared assignment. The chosen port reuses z from the seven-query test. -/
def nine (A R : Type) (d n m k : ℕ) :
    Strategy (R → Block A d n m k) (Address A R d) (Tapes R d n m k) 9 where
  plan B s := Schedule.fixed (queries B s)
  read B s bits := match bits with
    | [z, t, zt, a, b, c, e, zv, value] =>
      let Q := (B s.1).sys.trial s.2.2.1
      (((z != zt) == t) && !Q.bad (z != a) (z != b) (z != c) (z != e)) &&
        ((z != zv) == value)
    | _ => false
  bound _ _ := le_rfl

variable (B : R → Block A d n m k) (p : Address A R d → Bool)

theorem nine_accept (r : R) (i : Fin k) (s : System.Tapes d n m) :
    (nine A R d n m k).verifier.accept B (r,i,s) p =
      portPass (B r).sys.trial (localTable p r) ((B r).form i) (shared p ((B r).addr i)) s := by
  rcases s with ⟨u,z,t⟩
  rw [portPass, seven_accept]
  simp only [Strategy.verifier, nine, Schedule.fixed_answers]
  rfl

def Fits : Prop := ∃ w : A → Bool, ∀ r, ∃ g, (B r).Realizes w g

theorem perfect (fits : Fits B) :
    ∃ proof, ∀ s, (nine A R d n m k).verifier.accept B s proof = true := by
  obtain ⟨w, h⟩ := fits
  choose g valid using h
  let proof : Address A R d → Bool := Sum.elim w (fun rv => g rv.1 rv.2)
  refine ⟨proof, ?_⟩
  rintro ⟨r,i,s⟩
  rw [nine_accept]
  obtain ⟨lin, ok, agree⟩ := valid r
  change portPass (B r).sys.trial (g r) ((B r).form i) (w ((B r).addr i)) s = true
  rw [← agree i]
  exact port_perfect _ _ _ lin ((B r).sys.valid_pass _ lin ok) s

variable [Fintype R]

theorem rejected :
    (nine A R d n m k).verifier.rejected B p =
      ∑ r, (B r).failures (shared p) (localTable p r) := by
  rw [Verifier.rejected, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type]
  simp only [nine_accept, Block.failures, portReject]

theorem distance_bound :
    (∑ r, (B r).loss (shared p)) * Fintype.card (System.Tapes d n m) ≤
      24 * (nine A R d n m k).verifier.rejected B p := by
  rw [rejected, sum_mul, mul_sum]
  exact sum_le_sum fun r _ => (B r).distance_bound _ _

end DeltaCircuit.Interactive.PCP.Hadamard.Composition
