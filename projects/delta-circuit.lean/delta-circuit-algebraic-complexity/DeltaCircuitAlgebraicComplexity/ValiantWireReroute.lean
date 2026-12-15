import DeltaCircuitAlgebraicComplexity.ValiantWireIdeal

/-! Changing the side of an endpoint costs at most one alphabet.
Each product may be rerouted independently, with exact reconstruction. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K E I Q : Type} [Field K] [Fintype E] [Fintype I] {w : ℕ}

namespace Reroute

abbrev Moved (p q : E → Bool) := {e : E // p e ≠ q e}
abbrev Tag (a b : Ends E Bool) (Q : Type) := (Moved a.1 b.1 → Q) × (Moved a.2 b.2 → Q)

def changed (a b : Ends E Bool) : ℕ :=
  Fintype.card (Moved a.1 b.1) + Fintype.card (Moved a.2 b.2)

theorem card (a b : Ends E Bool) :
    Fintype.card (Tag a b (Fin w)) = w ^ changed a b := by
  simp [Tag,changed,pow_add]

def capture (a b : Ends E Bool) (z : Ends E Q) : Tag a b Q :=
  (fun e => z.1 e.val,fun e => z.2 e.val)

def restore {a b : Ends E Bool} (t : Tag a b Q) (z : Ends E Q) : Ends E Q :=
  (fun e => if h : a.1 e ≠ b.1 e then t.1 ⟨e,h⟩ else z.1 e,
   fun e => if h : a.2 e ≠ b.2 e then t.2 ⟨e,h⟩ else z.2 e)

def matchesSide {a b : Ends E Bool} (t : Tag a b Q) (s : Bool) (z : Ends E Q) : Prop :=
  (∀ e : Moved a.1 b.1, b.1 e.val = s → t.1 e = z.1 e.val) ∧
  (∀ e : Moved a.2 b.2, b.2 e.val = s → t.2 e = z.2 e.val)

omit [Fintype E] in
theorem both (a b : Ends E Bool) (t : Tag a b Q) (z o : Ends E Q) :
    matchesSide t false (splice b z o) ∧ matchesSide t true (splice b o z) ↔
      t = capture a b z := by
  constructor
  · rintro ⟨⟨l,r⟩,⟨L,R⟩⟩
    apply Prod.ext
    · funext e
      cases h : b.1 e.val
      · simpa [splice,h,capture] using l e h
      · simpa [splice,h,capture] using L e h
    · funext e
      cases h : b.2 e.val
      · simpa [splice,h,capture] using r e h
      · simpa [splice,h,capture] using R e h
  · rintro rfl
    constructor <;> constructor <;> intro e h <;> simp [capture,splice,h]

omit [Fintype E] in
theorem recover (a b : Ends E Bool) (z o : Ends E Q) :
    splice a (restore (capture a b z) (splice b z o)) o = splice a z o ∧
    splice a o (restore (capture a b z) (splice b o z)) = splice a o z := by
  constructor <;> apply Prod.ext <;> funext e
  all_goals first
    | solve | cases h : a.1 e <;> cases k : b.1 e <;> simp [splice,restore,capture,h,k]
    | solve | cases h : a.2 e <;> cases k : b.2 e <;> simp [splice,restore,capture,h,k]

def left {a b : Ends E Bool} (o : Ends E Q) (u : Ends E Q → K)
    (t : Tag a b Q) (z : Ends E Q) : K :=
  if matchesSide t false z then u (splice a (restore t z) o) else 0

def right {a b : Ends E Bool} (o : Ends E Q) (v : Ends E Q → K)
    (t : Tag a b Q) (z : Ends E Q) : K :=
  if matchesSide t true z then v (splice a o (restore t z)) else 0

theorem expand (a b : Ends E Bool) (o z : Ends E (Fin w)) (u v : Ends E (Fin w) → K) :
    u (splice a z o) * v (splice a o z) =
      ∑ t : Tag a b (Fin w), left o u t (splice b z o) * right o v t (splice b o z) := by
  rw [sum_eq_single (capture a b z)]
  · obtain ⟨h,k⟩ := (both a b (capture a b z) z o).mpr rfl
    obtain ⟨l,r⟩ := recover a b z o
    unfold left right
    rw [ite_eq_left h,ite_eq_left k,l,r]
  · intro t _ ne
    have bad := mt (both a b t z o).mp ne
    by_cases h : matchesSide t false (splice b z o)
    · have h' := fun k => bad ⟨h,k⟩
      simp only [right,ite_eq_right h',mul_zero]
    · simp only [left,ite_eq_right h,zero_mul]
  · simp

end Reroute

open Reroute

theorem Realizes.reroute {c : I → Ends E Bool} {o : Ends E (Fin w)}
    (h : Realizes K c o) (b : I → Ends E Bool) :
    Realizes K (fun p : Σ i, Tag (c i) (b i) (Fin w) => b p.1) o := by
  obtain ⟨u,v,eq⟩ := h
  refine ⟨fun p => Reroute.left o (u p.1) p.2,fun p => Reroute.right o (v p.1) p.2,fun z => ?_⟩
  rw [eq,Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => Reroute.expand (c i) (b i) o z (u i) (v i)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
