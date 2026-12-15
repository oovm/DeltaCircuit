import DeltaCircuitAlgebraicComplexity.ValiantGridDescentCoordinates

/-! Base change preserves all allowed source wirings and target prices. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
open Finset
open scoped Classical

open Terminal
variable {d : ℕ} {K E I : Type} [Field K] [Field E] {c r : ℝ}

def transport (f : K →+* E) (z : Format I K) : Format I E :=
  ⟨z.alphabet,z.finite,f ∘ z.data⟩

theorem unit (f : K →+* E) :
    transport f (oneBox I K) = oneBox I E := by
  simp [transport,oneBox,box,Function.comp_def]

theorem pair (f : K →+* E) (x y : Format I K) :
    transport f (x.pair y) = (transport f x).pair (transport f y) := by
  let := x.finite
  let := y.finite
  apply congrArg (fun t : Tensor I (x.alphabet × y.alphabet) E => box t)
  funext z
  exact map_mul f _ _

theorem wire (f : K →+* E) (g : Grid d) (s : Site d → Prop) :
    transport f (signal K g s) = signal E g s := by
  apply congrArg (fun t : Tensor (Arena d) Bool E => box t)
  funext z
  change f (array K (share false (Idle.image (place g) s)) z) =
    array E (share false (Idle.image (place g) s)) z
  unfold array
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem demands (f : K →+* E) (e : Fin d) :
    transport f (demand K e) = demand E e := wire f _ _

theorem stock_down (f : K →+* E) {z : Format (Arena d) E} (h : Stock d E c z r) :
    ∃ v, Stock d K c v r ∧ transport f v = z := by
  induction h with
  | empty => exact ⟨_,.empty,unit f⟩
  | push _ a ih =>
    obtain ⟨v,hv,rfl⟩ := ih
    cases a with
    | target e => exact ⟨_,.push hv (.target e),by rw [pair,demands]⟩
    | diagonal g s fits => exact ⟨_,.push hv (.diagonal g s fits),by rw [pair,wire]⟩
    | link g p => exact ⟨_,.push hv (.link g p),by rw [pair,wire]⟩

theorem target_down (f : K →+* E) {z : Format (Arena d) E} (h : Targets d E c z r) :
    ∃ v, Targets d K c v r ∧ transport f v = z := by
  induction h with
  | empty => exact ⟨_,.empty,unit f⟩
  | single e => exact ⟨_,.single e,demands f e⟩
  | pair _ _ l k =>
    obtain ⟨x,hx,rfl⟩ := l
    obtain ⟨y,hy,rfl⟩ := k
    exact ⟨_,.pair hx hy,pair _ _ _⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
