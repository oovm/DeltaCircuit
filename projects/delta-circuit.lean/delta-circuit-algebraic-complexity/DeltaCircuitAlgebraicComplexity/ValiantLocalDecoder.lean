import DeltaCircuitAlgebraicComplexity.ValiantSlotOrder

/-! Each node broadcasts a fixed-width address to its descendants. A
leaf can read only its own coordinate and the choices on its branch.
The formula's scalar weights are absorbed at leaves. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Mixed
open MvPolynomial

variable {I σ K : Type} [Field K]

namespace Profile

def Decoder (σ K : Type) : Profile I → Type
  | .tip _ => σ → K
  | .node j a b => Fin (2^j) → Decoder σ K a × Decoder σ K b

def contract (x : I → σ) : (s : Profile I) → Decoder σ K s → K
  | .tip i, f => f (x i)
  | .node j a b, f => ∑ r : Fin (2^j),
      contract x a (f r).1 * contract x b (f r).2

def silent : (s : Profile I) → Decoder σ K s
  | .tip _ => fun _ => 0
  | .node _ a b => fun _ => (silent a, silent b)

@[simp] theorem contract_silent (s : Profile I) (x : I → σ) :
    contract x s (silent s : Decoder σ K s) = 0 := by
  induction s with
  | tip => rfl
  | node j a b ih jh => simp [contract, silent, ih, jh]

end Profile

private theorem pad_sum {A : Type} (s : List A) (f : A → K) (n : ℕ) (le : s.length ≤ n) :
    (∑ r : Fin n, if h : r.val < s.length then f s[r.val] else 0) =
      (s.map f).sum := by
  induction s generalizing n with
  | nil => simp
  | cons a s ih =>
    cases n with
    | zero => simp at le
    | succ n =>
      rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
      simp only [Fin.val_zero, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
        List.getElem_cons_zero, Fin.val_succ, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      exact congrArg (f a + ·) (ih n (by simpa using le))

/-- Even when a child is reached from several different parent
addresses, its local rule can be chosen before the coordinates. -/
theorem packet_local (s : Profile I) (h : ℕ) (p : MvPolynomial σ K)
    (d : Depth p h) (budget : s.longest ≤ h) (c : K) :
    ∃ f : Profile.Decoder σ K s, ∀ x : I → σ,
      Profile.contract x s f = c * packet x s h p := by
  induction s generalizing h p c with
  | tip i =>
    exact ⟨fun z => c * constantCoeff (pderiv z p), fun _ => rfl⟩
  | node j a b il ir =>
    rw [Profile.longest] at budget
    have bound := (schedule_spec d).1
    let gates := schedule h p j
    let k := h-(j+1)
    have each (r : Fin (2^j)) :
        ∃ l : Profile.Decoder σ K a, ∃ u : Profile.Decoder σ K b,
        ∀ x : I → σ, Profile.contract x a l * Profile.contract x b u =
          if hr : r.val < gates.length then
            c * (gates[r.val].weight *
              (packet x a k gates[r.val].left * packet x b k gates[r.val].right))
          else 0 := by
      by_cases hr : r.val < gates.length
      · have child := bound.children j (by omega) gates[r.val] (List.getElem_mem hr)
        obtain ⟨l, el⟩ := il k _ child.1 (by unfold k; omega) (c * gates[r.val].weight)
        obtain ⟨u, eu⟩ := ir k _ child.2 (by unfold k; omega) 1
        refine ⟨l, u, fun x => ?_⟩
        rw [dite_eq_left hr, el, eu, one_mul, mul_assoc, mul_assoc]
      · exact ⟨Profile.silent a, Profile.silent b, fun x => by simp [hr]⟩
    choose l u eq using each
    refine ⟨fun r => (l r, u r), fun x => ?_⟩
    change (∑ r : Fin (2^j), Profile.contract x a (l r) * Profile.contract x b (u r)) = _
    rw [packet, ← List.sum_map_mul_left]
    refine (Finset.sum_congr rfl (fun r _ => eq r x)).trans ?_
    exact pad_sum gates (fun g => c * (g.weight *
      (packet x a k g.left * packet x b k g.right))) _ (bound.count j)

end DeltaCircuit.AlgebraicComplexity.Valiant.Mixed
