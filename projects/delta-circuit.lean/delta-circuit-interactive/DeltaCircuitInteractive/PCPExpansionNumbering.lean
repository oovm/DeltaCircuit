import DeltaCircuitInteractive.PCPExpansionNormalize
import DeltaCircuitInteractive.PCPRegularCircuit

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

variable {P Q V R : Type} {d c q : ℕ}

def relabel (e : P ≃ Q) (p : Fin d → Equiv.Perm Q) (i : Fin d) : Equiv.Perm P :=
  (e.trans (p i)).trans e.symm

theorem relabel_cut [Fintype P] [Fintype Q] (e : P ≃ Q) {p : Fin d → Equiv.Perm Q}
    (h : CutBound p c) : CutBound (relabel e p) c := by
  intro S small
  have mass (f : P → Bool) : weight (fun y => f (e.symm y)) = weight f :=
    Equiv.sum_comp e.symm (fun x => bit (f x))
  have bound := h (fun y => S (e.symm y))
    (by rw [mass, mass (fun x => !S x)]; exact small)
  rw [mass, ← Equiv.sum_comp e (fun y => ∑ i, bit (S (e.symm y) && !S (e.symm (p i y))))] at bound
  simpa only [Equiv.symm_apply_apply, relabel, Equiv.trans_apply] using bound

/-- One rule on initial segments supplies both the occurrence checks and
the extra walk ports. The rule must also handle empty occurrence sets. -/
abbrev Generator := ∀ n : ℕ, Family (Fin n)

def Valid (p : Generator) := ∀ n, CutBound (p n) 16

variable [Fintype R] [DecidableEq V] {n : ℕ}

def routes (p : Generator) (E : Instance V R q) (e : Port R ≃ Fin n) : Wiring E 8 :=
  wire E (fun v => relabel (numbered E e v) (p _))

theorem routes_expand [Fintype V] {p : Generator} (hp : Valid p)
    (E : Instance V R q) (e : Port R ≃ Fin n) : Expands (routes p E e) 16 :=
  wire_expands _ (fun v => relabel_cut (numbered E e v) (hp _))

def numberedGraph (p : Generator) (E : Instance V R q) (e : Port R ≃ Fin n) :
    Regular (Port R) 17 q :=
  overlay (split (routes p E e)) (relabel e (p n))

theorem numbered_spec [Fintype V] [NeZero q] {p : Generator} (hp : Valid p)
    (E : Instance V R q) (e : Port R ≃ Fin n) :
    let G := numberedGraph p E e
    CutBound G.step 16 ∧ (Sat G.graph ↔ Sat E) ∧
      (∀ f, ∃ g, violated E g ≤ 16 * violated G.graph f) ∧
      ∀ a b, Far E a b → Far G.graph a (b * 544) := by
  have exp := routes_expand hp E e
  have repair := decode exp (by decide)
  refine ⟨overlay_expands _ (relabel_cut e (hp n)),
    (overlay_iff _ _).trans (split_iff exp (by decide)), ?_, ?_⟩
  · intro f
    rw [numberedGraph, overlay_score]
    exact repair f
  · intro a b far f
    obtain ⟨g, hg⟩ := repair f
    rw [normalized_size, numberedGraph, overlay_score, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right 34 ((far g).trans (Nat.mul_le_mul_left b hg))).trans_eq
      (by ring)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
