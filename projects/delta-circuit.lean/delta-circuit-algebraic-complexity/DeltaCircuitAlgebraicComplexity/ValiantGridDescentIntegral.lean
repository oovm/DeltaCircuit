import DeltaCircuitAlgebraicComplexity.ValiantGridDescentExtension

/-! All source and target arrays have common natural multiplicities over every field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
open Finset
open scoped Classical

open Terminal
variable {d : ℕ} {K I : Type} [Field K] {c r : ℝ}

/-- A source has integer multiplicities even when its decoder is chosen
over a transcendental extension. The alphabet is literally unchanged. -/
def readNat (K : Type) [Field K] (v : Format I ℕ) : Format I K :=
  ⟨v.alphabet,v.finite,fun z => (v.data z : K)⟩

def unitNat (I : Type) : Format I ℕ :=
  ⟨Unit,inferInstance,fun _ => 1⟩

def pairNat (x y : Format I ℕ) : Format I ℕ :=
  let := x.finite
  let := y.finite
  ⟨x.alphabet × y.alphabet,inferInstance,
    fun z => x.data (fun i => (z i).1) * y.data (fun i => (z i).2)⟩

def signalNat (g : Grid d) (s : Site d → Prop) : Format (Arena d) ℕ :=
  ⟨Bool,inferInstance,fun z =>
    ∑ i : Bool, if share false (Idle.image (place g) s) i = z then 1 else 0⟩

theorem read_unit (K I : Type) [Field K] : readNat K (unitNat I) = oneBox I K := by
  simp [readNat,unitNat,oneBox,box]

theorem read_pair (K : Type) [Field K] (x y : Format I ℕ) :
    readNat K (pairNat x y) = (readNat K x).pair (readNat K y) := by
  let := x.finite
  let := y.finite
  apply congrArg (fun t : Tensor I (x.alphabet × y.alphabet) K => box t)
  funext z
  exact Nat.cast_mul _ _

theorem read_wire (K : Type) [Field K] (g : Grid d) (s : Site d → Prop) :
    readNat K (signalNat g s) = signal K g s := by
  apply congrArg (fun t : Tensor (Arena d) Bool K => box t)
  funext z
  simp only [signalNat,array,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem supply_nat {v : Format (Arena d) K} (h : Supply d K c v r) :
    ∃ w, readNat K w = v ∧ ∀ (L : Type) [Field L], Supply d L c (readNat L w) r := by
  cases h with
  | target e =>
    refine ⟨_,read_wire K _ _,fun L _ => ?_⟩
    rw [read_wire]
    exact .target e
  | diagonal g s fits =>
    refine ⟨_,read_wire K _ _,fun L _ => ?_⟩
    rw [read_wire]
    exact .diagonal g s fits
  | link g p =>
    refine ⟨_,read_wire K _ _,fun L _ => ?_⟩
    rw [read_wire]
    exact .link g p

theorem stock_nat {v : Format (Arena d) K} (h : Stock d K c v r) :
    ∃ w, readNat K w = v ∧ ∀ (L : Type) [Field L], Stock d L c (readNat L w) r := by
  induction h with
  | empty => exact ⟨_,read_unit K _,fun L _ => by rw [read_unit]; exact .empty⟩
  | push _ a ih =>
    obtain ⟨u,rfl,hu⟩ := ih
    obtain ⟨v,rfl,hv⟩ := supply_nat a
    exact ⟨_,read_pair K u v,fun L _ => by rw [read_pair]; exact .push (hu L) (hv L)⟩

theorem targets_nat {v : Format (Arena d) K} (h : Targets d K c v r) :
    ∃ w, readNat K w = v ∧ ∀ (L : Type) [Field L], Targets d L c (readNat L w) r := by
  induction h with
  | empty => exact ⟨_,read_unit K _,fun L _ => by rw [read_unit]; exact .empty⟩
  | single e =>
    refine ⟨_,read_wire K _ _,fun L _ => ?_⟩
    rw [read_wire]
    exact .single e
  | pair _ _ l k =>
    obtain ⟨u,rfl,hu⟩ := l
    obtain ⟨v,rfl,hv⟩ := k
    exact ⟨_,read_pair K u v,fun L _ => by rw [read_pair]; exact .pair (hu L) (hv L)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
