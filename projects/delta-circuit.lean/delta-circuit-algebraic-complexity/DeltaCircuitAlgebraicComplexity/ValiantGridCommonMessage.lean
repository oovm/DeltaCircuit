import DeltaCircuitAlgebraicComplexity.ValiantGridCutRank

/-! A single message sent before both the cut and the second assignment.
The decoder can be arbitrary. Even an infinite family of cuts observes
only finitely many edges. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
open scoped Classical

variable {n : ℕ} {I B K : Type} [Field K] (f : I → Cut n)

abbrev Observed := {a : Edge n // ∃ i, cross (f i) a}
abbrev Summary := Observed f → Bool

def observe (x : Assignment n) : Summary f := fun a => x a.val

def fill (z : Summary f) : Assignment n :=
  fun a => if h : ∃ i, cross (f i) a then z ⟨a,h⟩ else false

theorem observe_fill (z : Summary f) : observe f (fill f z) = z := by
  funext a
  simp [observe,fill,a.property]

theorem observe_iff (x y : Assignment n) :
    observe f x = observe f y ↔ ∀ i, restrict (f i) x = restrict (f i) y := by
  constructor
  · intro h i
    exact (agreement _ _ _).mp fun a ha => congrFun h ⟨a,i,ha⟩
  · intro h
    funext a
    obtain ⟨i,hi⟩ := a.property
    exact (agreement _ _ _).mpr (h i) a hi

def Common (send : Assignment n → B) (reply : B → I → Assignment n → K) : Prop :=
  ∀ x i y, reply (send x) i y = table K (f i) x y

theorem common_iff (K : Type) [Field K] (send : Assignment n → B) :
    (∃ reply : B → I → Assignment n → K, Common f send reply) ↔
    ∀ x y, send x = send y → observe f x = observe f y := by
  constructor
  · rintro ⟨reply,ok⟩ x y h
    apply (observe_iff f x y).mpr
    intro i
    have e := congrArg (fun b => reply b i y) h
    simp only [ok _ _ _,entry] at e
    by_contra ne
    simp [ne] at e
  · intro h
    let rep := Function.invFun send
    refine ⟨fun b i y => table K (f i) (rep b) y,?_⟩
    intro x i y
    have same := h (rep (send x)) x (Function.invFun_eq ⟨x,rfl⟩)
    change table K (f i) (rep (send x)) y = table K (f i) x y
    rw [entry,entry,(observe_iff f _ _).mp same i]

theorem common_upper (K : Type) [Field K] :
    ∃ reply : Summary f → I → Assignment n → K, Common f (observe f) reply :=
  (common_iff f K _).mpr fun _ _ eq => eq

theorem common_lower [Fintype B] (send : Assignment n → B)
    (reply : B → I → Assignment n → K) (ok : Common f send reply) :
    2 ^ Fintype.card (Observed f) ≤ Fintype.card B := by
  have inj : Function.Injective (send ∘ fill f) := by
    intro x y h
    simpa only [observe_fill] using (common_iff f K send).mp ⟨reply,ok⟩ (fill f x) (fill f y) h
  simpa [Summary] using Fintype.card_le_of_injective _ inj

/-- At the minimum size even the encoding is forced, up to a renaming. -/
theorem common_optimal [Fintype B] (send : Assignment n → B)
    (reply : B → I → Assignment n → K) (ok : Common f send reply)
    (size : Fintype.card B = 2 ^ Fintype.card (Observed f)) :
    ∃ e : Summary f ≃ B, ∀ x, send x = e (observe f x) := by
  have same := (common_iff f K send).mp ⟨reply,ok⟩
  have inj : Function.Injective (send ∘ fill f) := by
    intro x y h
    simpa only [observe_fill] using same (fill f x) (fill f y) h
  have eq : Fintype.card (Summary f) = Fintype.card B := by simp [Summary,size]
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,eq⟩
  refine ⟨Equiv.ofBijective _ bij, fun x => ?_⟩
  obtain ⟨z,hz⟩ := bij.2 (send x)
  have hx : z = observe f x := by simpa only [observe_fill] using same (fill f z) x hz
  rw [← hx]
  exact hz.symm

end DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
