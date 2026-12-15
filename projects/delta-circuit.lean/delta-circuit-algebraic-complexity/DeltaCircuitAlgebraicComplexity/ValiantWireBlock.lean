import DeltaCircuitAlgebraicComplexity.ValiantWireSlices

/-! Transfer the row-wise slice test to endpoint cuts, without a common pair of wires. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset Slices
open scoped Classical

variable {K J D I Q : Type} [Field K] [Fintype I] {w : ℕ}

/-- The selected side sees precisely column block j and may inspect any
row endpoints outside that block. The opposite side is unrestricted there. -/
def Isolates (a : Ends (J × D) Bool) (j : J) (b : Bool) : Prop :=
  (∀ e, a.1 (j,e) ≠ b) ∧ (∀ k e, a.2 (k,e) = b ↔ k = j)

def blocks (x y : J → D → Q) : Ends (J × D) Q :=
  (Function.uncurry x,Function.uncurry y)

def fromRest (j : J) (z : Rest J (D → Q) j) (a : D → Q) : J → D → Q :=
  fun k => if hk : k = j then a else z ⟨k,hk⟩

def sideView (c : Ends (J × D) Bool) (o : Ends (J × D) Q) (b : Bool)
    (z : Ends (J × D) Q) := if b then splice c o z else splice c z o

theorem Isolates.views {c : Ends (J × D) Bool} {j : J} {b : Bool} (h : Isolates c j b)
    (o : Ends (J × D) Q) (x y : J → D → Q) :
    sideView c o b (blocks (fromRest j (away j x) (y j)) (fun _ => y j)) =
      sideView c o b (blocks x y) ∧
    sideView c o (!b) (blocks x (fromRest j (away j y) (x j))) =
      sideView c o (!b) (blocks x y) := by
  obtain ⟨row,col⟩ := h
  constructor
  · apply Prod.ext
    · funext ⟨k,e⟩
      by_cases hk : k = j
      · subst k
        specialize row e
        cases b <;> cases he : c.1 (j,e) <;> simp [sideView,splice,he] at row ⊢
      · cases b <;> simp [sideView,splice,blocks,fromRest,hk,away]
    · funext ⟨k,e⟩
      specialize col k e
      by_cases hk : k = j
      · subst k
        cases b <;> simp [sideView,splice,blocks]
      · cases b <;> cases he : c.2 (k,e) <;> simp [sideView,splice,he,hk] at col ⊢
  · apply Prod.ext
    · cases b <;> rfl
    · funext ⟨k,e⟩
      by_cases hk : k = j
      · subst k
        have he := (col j e).mpr rfl
        cases b <;> simp [sideView,splice,he]
      · cases b <;> simp [sideView,splice,blocks,fromRest,hk,away]

variable [Fintype J] [Fintype D] {c : I → Ends (J × D) Bool} {o : Ends (J × D) (Fin w)}

theorem Realizes.blocks_lower (h : Realizes K c o)
    (d : I → J) (b : I → Bool) (iso : ∀ i, Isolates (c i) (d i) (b i)) :
    w ^ Fintype.card D ≤ Fintype.card I := by
  obtain ⟨u,v,eq⟩ := h
  let U (i : I) := if b i then v i else u i
  let V (i : I) := if b i then u i else v i
  let L (i : I) (z : Rest J (D → Fin w) (d i)) (a : D → Fin w) :=
    U i (sideView (c i) o (b i) (blocks (fromRest (d i) z a) (fun _ => a)))
  let R (i : I) (x : J → D → Fin w) (z : Rest J (D → Fin w) (d i)) :=
    V i (sideView (c i) o (!(b i)) (blocks x (fromRest (d i) z (x (d i)))))
  rw [← Fintype.card_fin w,← Fintype.card_fun]
  apply Slices.lower d L R
  intro x y
  have diag : (blocks x y).1 = (blocks x y).2 ↔ x = y := by
    exact ⟨fun e => funext fun j => funext fun a => congrFun e (j,a),fun e => by rw [e]; rfl⟩
  trans agree K (blocks x y)
  · unfold agree
    by_cases h : x = y
    · rw [ite_eq_left h,ite_eq_left (diag.mpr h)]
    · rw [ite_eq_right h,ite_eq_right (mt diag.mp h)]
  rw [eq]
  apply sum_congr rfl
  intro i _
  obtain ⟨left,right⟩ := (iso i).views o x y
  unfold L R
  rw [left,right]
  cases hb : b i <;> simp [U,V,sideView,hb,mul_comm]

theorem unit_of_blocks (d : I → J) (b : I → Bool) (iso : ∀ i, Isolates (c i) (d i) (b i))
    (small : Fintype.card I < w ^ Fintype.card D) :
    (1 : Equations I (J × D) w) ∈ relations c o :=
  unit_iff_no_finite_solution.mpr fun _ _ _ h =>
    (not_lt_of_ge (h.blocks_lower d b iso)) small

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
