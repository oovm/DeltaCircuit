import DeltaCircuitQueryComplexity.FixedResponse

namespace DeltaCircuit.QueryComplexity

open DeltaCircuit.Budget DeltaCircuit.Probe

namespace Address

variable {n : ℕ}

abbrev Input (n : ℕ) := Word n × (Word n → Bool)

def lookup (x : Input n) : Bool := x.2 x.1

def shift (δ x : Input n) : Input n :=
  (fun i => x.1 i != δ.1 i, fun a => x.2 a != δ.2 a)

def mark (a : Word n) : Input n := (fun _ => false, fun j => decide (j = a))

def move (a b : Word n) : Input n := (fun i => a i != b i, fun _ => false)

theorem mark_response (x : Input n) (a : Word n) :
    responses shift lookup x (mark a) = decide (x.1 = a) := by
  have h : (fun i => x.1 i != false) = x.1 := by funext i; simp
  unfold responses lookup shift mark
  dsimp only
  rw [h]
  cases x.2 x.1 <;> cases decide (x.1 = a) <;> rfl

theorem move_lookup (x : Input n) (a : Word n) :
    lookup (shift (move x.1 a) x) = x.2 a := by
  have h : (fun i => x.1 i != (x.1 i != a i)) = a := by
    funext i
    cases x.1 i <;> cases a i <;> rfl
  simp only [lookup, shift, move, h]
  cases x.2 a <;> rfl

/-- A difference row recovers the address. The base output resolves the
remaining symmetry between a table and its complement. -/
theorem pointed_injective (n : ℕ) :
    Function.Injective (fun x : Input n => (lookup x, responses shift lookup x)) := by
  rintro ⟨a,f⟩ ⟨b,g⟩ eq
  obtain ⟨base, rows⟩ := Prod.mk.inj eq
  have addr := congrFun rows (mark b)
  rw [mark_response, mark_response] at addr
  have ab : a = b := by simpa using addr
  subst b
  refine Prod.ext rfl (funext fun j => ?_)
  have hj := congrFun rows (move a j)
  unfold responses at hj
  rw [move_lookup (a,f) j, move_lookup (a,g) j, base] at hj
  change f j = g j
  change (f j != lookup (a,g)) = (g j != lookup (a,g)) at hj
  have cancel (u v z : Bool) (h : (u != z) = (v != z)) : u = v := by
    cases u <;> cases v <;> cases z <;> first | rfl | contradiction
  exact cancel _ _ _ hj

theorem input_size (n : ℕ) : Fintype.card (Input n) = 2^(n + 2^n) := by
  simp [Input, Word, Fintype.card_prod, pow_add]

theorem fixed_lower {Q : Type} {answer : Q → Input n → Bool} {b : ℕ}
    (stable : Stable answer shift) (h : Fixed answer lookup b) : n + 2^n ≤ b := by
  have le := h.pointed_bound stable (pointed_injective n)
  rw [input_size] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

end Address

end DeltaCircuit.QueryComplexity
