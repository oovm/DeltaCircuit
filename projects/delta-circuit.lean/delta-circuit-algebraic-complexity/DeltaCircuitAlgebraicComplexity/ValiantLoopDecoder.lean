import DeltaCircuitAlgebraicComplexity.ValiantTerminalRewire

/-! A single shared state closes the two ends of a chain; all interior
slots check equality locally. Zero-bit joins multiply the checks. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal.Loop
open Mixed Profile

def trunk : ℕ → Profile ℕ
  | 0 => .tip 0
  | d+1 => .node 0 (trunk d) (.tip (d+1))

def loopTree (w d : ℕ) := Profile.node w (trunk d) (.tip (d+1))

theorem shape (w d : ℕ) :
    (loopTree w d).slots = List.range (d+2) ∧ (loopTree w d).longest = w+1+d := by
  have main : (trunk d).slots = List.range (d+1) ∧ (trunk d).longest = d := by
    induction d with
    | zero => simp [trunk, slots, longest]
    | succ d ih =>
      simp only [trunk, slots, longest, ih.1, ih.2, Nat.max_zero]
      rw [List.range_succ (n := d+1)]
      exact ⟨rfl, by omega⟩
  simp only [loopTree, slots, longest, main.1, main.2, Nat.max_zero]
  rw [List.range_succ (n := d+1)]
  exact ⟨rfl, trivial⟩

variable {Q K : Type} [Field K] [DecidableEq Q]

def bit (K : Type) [Field K] (x y : Q) : K := if x = y then 1 else 0

def checks (K : Type) [Field K] (r : Q) :
    (d : ℕ) → Decoder (Var ℕ Q) K (trunk d)
  | 0 => fun p => bit K p.2.1 r
  | d+1 => fun _ => (checks K r d, fun p => bit K p.2.1 p.2.2)

def middle (K : Type) [Field K] (d : ℕ) (e : ℕ → Q × Q) : K :=
  ∏ i : Fin d, bit K (e (i.val+1)).1 (e (i.val+1)).2

theorem check_value (K : Type) [Field K] (r : Q) (d : ℕ) (e : ℕ → Q × Q) :
    contract (pick e) (trunk d) (checks K r d) =
      bit K (e 0).1 r * middle K d e := by
  induction d with
  | zero => simp [trunk, checks, contract, pick, middle]
  | succ d ih =>
    change (∑ _ : Fin 1, contract (pick e) (trunk d) (checks K r d) *
      bit K (e (d+1)).1 (e (d+1)).2) = _
    rw [Fin.sum_univ_one, ih]
    unfold middle
    rw [Fin.prod_univ_castSucc, mul_assoc]
    rfl

def group (K : Type) [Field K] (w d : ℕ) : Group ℕ (Fin (2^w)) K :=
  ⟨loopTree w d, fun r => (checks K r d, fun p => bit K r p.2.2)⟩

theorem group_value (K : Type) [Field K] (w d : ℕ) (e : ℕ → Fin (2^w) × Fin (2^w)) :
    (group K w d).table (List.range (d+2)) e =
      middle K d e * bit K (e 0).1 (e (d+1)).2 := by
  have perm : (loopTree w d).slots.Perm (List.range (d+2)) := (shape w d).1 ▸ .refl _
  refine (localSum_eq _ _ perm List.nodup_range (group K w d).rules (pick e)).trans ?_
  change (∑ r : Fin (2^w), contract (pick e) (trunk d) (checks K r d) *
    bit K r (e (d+1)).2) = _
  simp_rw [check_value]
  rw [Finset.sum_eq_single (e 0).1]
  · simp [bit]
  · intro r _ hr
    simp [bit, Ne.symm hr]
  · simp

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal.Loop
