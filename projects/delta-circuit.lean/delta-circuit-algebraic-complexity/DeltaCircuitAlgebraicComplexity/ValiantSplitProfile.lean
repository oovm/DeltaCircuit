import DeltaCircuitAlgebraicComplexity.ValiantFirstSplit

/-! Group the entire response by the ordered slot tree and the distance
to each first split. For a fixed profile, the sums over the selected
gates are nested, not expanded into independent new summands. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Mixed
open MvPolynomial

variable {K σ I : Type} [Field K]

inductive Profile (I : Type) where
  | tip (slot : I)
  | node (bits : ℕ) (left right : Profile I)

namespace Profile

def leaves : Profile I → ℕ
  | .tip _ => 1
  | .node _ l r => l.leaves + r.leaves

/-- Charge the address of a product to each of its descendants. -/
def total : Profile I → ℕ
  | .tip _ => 0
  | .node j l r => j*(l.leaves + r.leaves) + l.total + r.total

def longest : Profile I → ℕ
  | .tip _ => 0
  | .node j l r => j+1 + max l.longest r.longest

theorem amortized (t : Profile I) : t.total ≤ t.longest * t.leaves := by
  induction t with
  | tip => simp [total]
  | node j l r ih jh =>
    have hl := ih.trans (Nat.mul_le_mul_right l.leaves (le_max_left l.longest r.longest))
    have hr := jh.trans (Nat.mul_le_mul_right r.leaves (le_max_right l.longest r.longest))
    simp only [leaves, total, longest, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega

end Profile

def pairs {A B C : Type} (l : List A) (r : List B) (f : A → B → C) : List C :=
  l.flatMap fun a => r.map (f a)

def shapes : ℕ → List I → List (Profile I)
  | _, [] => []
  | _, [i] => [.tip i]
  | 0, _::_::_ => []
  | h+1, i::k::is =>
    (List.range (h+1)).flatMap fun j =>
      (forks (i::k::is)).flatMap fun z =>
        pairs (shapes (h-j) z.1) (shapes (h-j) z.2) (.node j)
termination_by h _ => h
decreasing_by all_goals omega

theorem shape_budget (h : ℕ) (l : List I) (s : Profile I) (mem : s ∈ shapes h l) :
    s.leaves = l.length ∧ s.longest ≤ h ∧ s.total ≤ h*l.length := by
  suffices s.leaves = l.length ∧ s.longest ≤ h from
    ⟨this.1, this.2, s.amortized.trans (Nat.mul_le_mul this.2 this.1.le)⟩
  induction h using Nat.strong_induction_on generalizing l s with
  | ind h ih =>
    match l with
    | [] => simp [shapes] at mem
    | [i] =>
      simp only [shapes, List.mem_singleton] at mem
      subst s
      simp [Profile.leaves, Profile.longest]
    | i::k::is =>
      cases h with
      | zero => simp [shapes] at mem
      | succ h =>
        simp only [shapes, List.mem_flatMap, pairs, List.mem_map] at mem
        obtain ⟨j, hj, z, hz, a, ha, b, hb, rfl⟩ := mem
        have dj := List.mem_range.mp hj
        have left := ih (h-j) (by omega) _ _ ha
        have right := ih (h-j) (by omega) _ _ hb
        have len := fork_size _ _ hz
        simp only [Profile.leaves, Profile.longest, left.1, right.1]
        exact ⟨len.2.2, by omega⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Mixed
