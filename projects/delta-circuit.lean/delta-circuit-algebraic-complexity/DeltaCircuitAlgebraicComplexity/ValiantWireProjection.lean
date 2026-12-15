import DeltaCircuitAlgebraicComplexity.ValiantWireLeak

/-! On a chosen set of wires only the endpoints read on the wrong side need messages. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype I] {w : ℕ}

def fill (S : Finset E) (b : E → Fin w) (x : ↥S → Fin w) (j : E) : Fin w :=
  if h : j ∈ S then x ⟨j,h⟩ else b j

def query (S : Finset E) (b : E → Fin w) (x y : ↥S → Fin w) : Ends E (Fin w) :=
  (fill S b x,fill S b y)

theorem query_diag (S : Finset E) (b : E → Fin w) (x y : ↥S → Fin w) :
    (query S b x y).1 = (query S b x y).2 ↔ x = y := by
  constructor
  · intro h
    funext j
    simpa [query,fill,j.property] using congrFun h j.val
  · rintro rfl
    rfl

def wrong (S : Finset E) (p : E → Bool) (v : Bool) := S.filter (fun i => p i = v)

def send (S : Finset E) (p : E → Bool) (v : Bool) (x : ↥S → Fin w) :
    ↥(wrong S p v) → Fin w := fun i => x ⟨i.val,(mem_filter.mp i.property).1⟩

theorem fill_sent (S : Finset E) (b : E → Fin w) (x : ↥S → Fin w)
    (p : E → Bool) (i : E) (v : Bool) (h : p i = v) :
    fill (wrong S p v) b (send S p v x) i = fill S b x i := by
  by_cases hi : i ∈ S
  · have mem : i ∈ wrong S p v := mem_filter.mpr ⟨hi,h⟩
    simp [fill,mem,hi,send]
  · simp [wrong,fill,hi]

def leaks (S : Finset E) (a : Ends E Bool) (rev : Bool) :=
  (wrong S a.1 (!rev)).card + (wrong S a.2 rev).card

theorem query_charge (S : Finset E) (o : Ends E (Fin w)) (a : Ends E Bool) (rev : Bool) :
    Charge a o (query S o.1) (w ^ leaks S a rev) := by
  let U := ↥(wrong S a.1 (!rev)) → Fin w
  let V := ↥(wrong S a.2 rev) → Fin w
  let row (x : ↥S → Fin w) (v : V) : Ends E (Fin w) :=
    (fill S o.1 x,fill (wrong S a.2 rev) o.1 v)
  let col (p : U × (↥S → Fin w)) : Ends E (Fin w) :=
    (fill (wrong S a.1 (!rev)) o.1 p.1,fill S o.1 p.2)
  let see (s : Bool) (z : Ends E (Fin w)) := if s then splice a o z else splice a z o
  refine ⟨U,V,inferInstance,inferInstance,send S a.1 (!rev),send S a.2 rev,
    fun x v => see rev (row x v),fun p => see (!rev) (col p),?_,?_⟩
  · simp [U,V,leaks,pow_add]
  · cases rev
    · left
      intro x y
      constructor
      · refine Prod.ext (by rfl) ?_
        funext i
        cases h : a.2 i <;> simp [see,row,splice,query,h,fill_sent S o.1 y a.2 i _ h]
      · refine Prod.ext ?_ (by rfl)
        funext i
        cases h : a.1 i <;> simp [see,col,splice,query,h] <;>
          exact (fill_sent S o.1 x a.1 i _ h).symm
    · right
      intro x y
      constructor
      · refine Prod.ext (by rfl) ?_
        funext i
        cases h : a.2 i <;> simp [see,row,splice,query,h,fill_sent S o.1 y a.2 i _ h]
      · refine Prod.ext ?_ (by rfl)
        funext i
        cases h : a.1 i <;> simp [see,col,splice,query,h] <;>
          exact (fill_sent S o.1 x a.1 i _ h).symm

variable {c : I → Ends E Bool} {o : Ends E (Fin w)}

theorem Realizes.projection (h : Realizes K c o) (S : Finset E) (rev : I → Bool) :
    w^S.card ≤ ∑ i, w ^ leaks S (c i) (rev i) := by
  simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] using
    h.leak _ (query_diag S o.1) _ (fun i => query_charge S o (c i) (rev i))

theorem unit_of_projection [Fintype E] (S : Finset E) (rev : I → Bool)
    (cheap : (∑ i, w ^ leaks S (c i) (rev i)) < w^S.card) :
    (1 : Equations I E w) ∈ relations c o :=
  unit_iff_no_finite_solution.mpr fun _ _ _ h => (not_lt_of_ge (h.projection S rev)) cheap

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
