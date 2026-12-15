import DeltaCircuitAlgebraicComplexity.ValiantReadLedger
import DeltaCircuitAlgebraicComplexity.ValiantReadFan

/-! A single fixed tree must pay for every choice of one representative
from each selected row and each selected column, even after inspecting
its leaf counts. Other variables are unconstrained. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

open ProbeRoute Quartic TrivSqZeroExt
variable {K A B : Type} [Field K] {s n : ℕ} {R : Vars n → ℕ}
  {l r : Fin (n+1)} {c : ℕ}

def leftPick (l : Fin (n+1)) (f : A ↪ State n) (L : State n → State n) (a : A) :
    Vars n := (some l, f a, L (f a))

def rightPick (r : Fin (n+1)) (g : B ↪ State n) (H : State n → State n) (b : B) :
    Vars n := (some r, H (g b), g b)

def payload (K : Type) [Field K] (f : A ↪ State n) (g : B ↪ State n)
    (u v : State n) : Jet K (A × B) :=
  inr (fun i => if f i.1 = v ∧ g i.2 = u then 1 else 0)

def test (K : Type) [Field K] (l r : Fin (n+1)) (c : ℕ) (f : A ↪ State n)
    (g : B ↪ State n) (L H : State n → State n) (x : Vars n) (i : A × B) : Jet K (A × B) :=
  fan l c r (n+1) L H (payload K f g) (f i.1,g i.2) (Address.number x.1) x.2.1 x.2.2

theorem observe (K : Type) [Field K] (hl : 0 < l.val) (lc : l.val < c) (cr : c < r.val)
    (f : A ↪ State n) (g : B ↪ State n) (L H : State n → State n) (i : A × B) :
    (aeval (test K l r c f g L H) (squareEntry K n) i).snd = Pi.single i 1 := by
  let w := fan l c r (n+1) L H (payload K f g) (f i.1,g i.2)
  have h := map_walk (test K l r c f g L H) (Pi.evalAlgHom K _ i) Address.number w
    (fun _ _ _ => rfl) (slots n) 0 0
  rw [Address.numbering] at h
  have eq : aeval (test K l r c f g L H) (squareEntry K n) i =
      payload K f g (g i.2) (f i.1) :=
    h.trans (fan_read hl lc cr r.isLt _ _ _ _ _ _)
  rw [eq]
  funext j
  simp [payload,Pi.single_apply,Prod.ext_iff]

variable [Fintype A] [Fintype B] [Nonempty (A × B)]

theorem outside (K : Type) [Field K] (l r : Fin (n+1)) (c : ℕ) (f : A ↪ State n)
    (g : B ↪ State n) (L H : State n → State n) (x : Vars n)
    (off : x ∉ univ.image (leftPick l f L) ∪ univ.image (rightPick r g H)) :
    Flat (test K l r c f g L H x) := by
  obtain ⟨z⟩ := ‹Nonempty (A × B)›
  have addr (t : Fin (n+1)) (h : Address.number x.1 = t.val) : x.1 = some t := by
    cases e : x.1 with
    | none => simp [e,Address.number] at h; omega
    | some j => exact congrArg some (Fin.ext (by simpa [e,Address.number] using h))
  refine ⟨test K l r c f g L H x z,fun i => ?_⟩
  unfold test fan
  split
  · rfl
  split
  · rename_i eq
    have miss (a : A) : ¬ (x.2.1 = f a ∧ x.2.2 = L (f a)) := by
      intro h
      exact off (mem_union_left _ (mem_image.mpr ⟨a,mem_univ _,Prod.ext (addr l eq).symm
        (Prod.ext h.1.symm h.2.symm)⟩))
    simp only [spike,ite_eq_right (miss _)]
  split
  · rfl
  split
  · rename_i eq
    have miss (b : B) : ¬ (x.2.1 = H (g b) ∧ x.2.2 = g b) := by
      intro h
      exact off (mem_union_right _ (mem_image.mpr ⟨b,mem_univ _,Prod.ext (addr r eq).symm
        (Prod.ext h.1.symm h.2.symm)⟩))
    simp only [spike,ite_eq_right (miss _)]
  rfl

theorem Ledger.rectangle [Nontrivial (A × B)] (h : Ledger (squareEntry K n) s R)
    (hl : 0 < l.val) (lc : l.val < c) (cr : c < r.val)
    (f : A ↪ State n) (g : B ↪ State n) (L H : State n → State n) :
    Fintype.card A * Fintype.card B ≤
      2 * ((∑ i, R (leftPick l f L i)) + ∑ j, R (rightPick r g H j)) := by
  let S := univ.image (leftPick l f L)
  let T := univ.image (rightPick r g H)
  have fixed (x : Vars n) : ∃ v, ∀ i, (test K l r c f g L H x i).snd = v := by
    obtain ⟨z⟩ := ‹Nonempty (A × B)›
    refine ⟨(test K l r c f g L H x z).snd,fun i => ?_⟩
    unfold test fan
    split
    · rfl
    split
    · unfold spike; split <;> split <;> rfl
    split
    · rfl
    split
    · unfold spike; split <;> split <;> rfl
    rfl
  have le := h.local_bound _ (S ∪ T) fixed (outside K l r c f g L H)
  rw [charge_diagonal _ (observe K hl lc cr f g L H),Fintype.card_prod] at le
  have dis : Disjoint S T := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,eq⟩ := mem_image.mp hy
    have e : r = l := Option.some.inj (congrArg Prod.fst eq)
    omega
  have fi : Function.Injective (leftPick l f L) := fun a b eq =>
    f.injective (congrArg (fun x => x.2.1) eq)
  have gi : Function.Injective (rightPick r g H) := fun a b eq =>
    g.injective (congrArg (fun x => x.2.2) eq)
  rw [sum_union dis] at le
  unfold S T at le
  rwa [sum_image fi.injOn,sum_image gi.injOn] at le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
