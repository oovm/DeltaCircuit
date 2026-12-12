import DeltaCircuitAlgebraicComplexity.ValiantNetworkTensor

/-! Separate the matrix slots from the exposed ports. A node puts
one independent diagonal on its descendants, padded by a fixed basis
vector at every other site. No decoder coefficient enters this input. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Mixed Profile Terminal

abbrev Site (d : ℕ) := Fin (d+1) ⊕ Port d

variable {d : ℕ} {I Q K : Type}

open scoped Classical in
def share (base : Q) (S : I → Prop) : Words I Q :=
  fun r i => if S i then r else base

def members (d : ℕ) (s : Profile ℕ) : Site d → Prop
  | .inl i => i.val ∈ s.slots
  | .inr _ => False

def addresses (d : ℕ) : (s : Profile ℕ) → Words (Site d) s.Labels
  | .tip _ => fun r _ => r
  | .node j l r =>
    pair (share (0 : Fin (2^j)) (members d (.node j l r)))
      (pair (addresses d l) (addresses d r))

theorem addresses_node [Field K] (d j : ℕ) (l r : Profile ℕ) :
    array K (addresses d (.node j l r)) =
      tensor (array K (share (0 : Fin (2^j)) (members d (.node j l r))))
        (tensor (array K (addresses d l)) (array K (addresses d r))) := by
  change array K (pair (share (0 : Fin (2^j)) (members d (.node j l r)))
    (pair (addresses d l) (addresses d r))) = _
  rw [array_pair, array_pair]

theorem addresses_tip (K : Type) [Field K] (d i : ℕ) :
    array K (addresses d (.tip i)) = fun _ => 1 := by
  classical
  change array K (fun a (_ : Site d) => (a : Unit)) = fun _ => 1
  funext x
  rw [array, Fintype.sum_unique]
  exact ite_eq_left (Subsingleton.elim _ _)

theorem trace_addresses (s : Profile ℕ) (a : s.Labels)
    (i : Fin (d+1)) (hi : i.val ∈ s.slots) :
    traceAt i.val s (addresses d s a (.inl i)) = traceAt i.val s a := by
  induction s with
  | tip => rfl
  | node j l r il ir =>
    obtain ⟨b, u, v⟩ := a
    have mem : members d (.node j l r) (.inl i) := hi
    rw [slots, List.mem_append] at hi
    by_cases h : i.val ∈ l.slots
    · simp only [addresses, pair, share, mem, ↓reduceIte, traceAt, h, il u h]
    · simp only [addresses, pair, share, mem, ↓reduceIte, traceAt, h, ir v (hi.resolve_left h)]

theorem factor_addresses (s : Profile ℕ) (f : Decoder Q K s) (a : s.Labels)
    (i : Fin (d+1)) (hi : i.val ∈ s.slots) :
    factor i.val s f (addresses d s a (.inl i)) = factor i.val s f a :=
  factor_local _ _ _ _ _ (trace_addresses s a i hi)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
