import DeltaCircuitAlgebraicComplexity.ValiantWireBlockReadout

/-! Select one endpoint on each wire of J, in either orientation.
One readout of the actual subtotal separates every pair of row labels. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

def picks (J : Set E) (c : Ends E Bool) : Prop :=
  (∀ e ∈ J, c.1 e ≠ c.2 e) ∧ (∀ e ∉ J, c.1 e = true ∧ c.2 e = true)

def label (J : Set E) (o : Input E w) (x : J → Fin w) : Input E w :=
  let f := fun e => if he : e ∈ J then x ⟨e,he⟩ else o.1 e
  (f,f)

theorem labels_equal (J : Set E) (o : Input E w) (c : Ends E Bool) (pick : picks J c)
    (x y : J → Fin w) : onBlock K J (splice c (label J o x) (label J o y)) =
      if x = y then 1 else 0 := by
  unfold onBlock
  congr 1
  apply propext
  constructor
  · intro h
    funext e
    have diff := pick.1 e e.property
    have same := h e e.property
    cases l : c.1 e <;> cases r : c.2 e <;>
      simp [splice,label,e.property,l,r] at diff same
    all_goals first | exact same | exact same.symm
  · rintro rfl e _
    rw [splice_same]
    rfl

omit [Fintype E] in
theorem splice_install (J : Set E) (c : Ends E Bool) (pick : picks J c)
    (x y z : Input E w) :
    splice c x (install J y z) = install J (splice c x y) z := by
  apply Prod.ext <;> funext e <;> by_cases he : e ∈ J
  all_goals first | simp [splice,install,he,(pick.2 e he).1,(pick.2 e he).2] | simp [splice,install,he]

theorem Least.row_tests (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty)
    (J : Set E) (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i)) :
    ∃ φ : Table E K w →ₗ[K] K, ∀ c, picks J c → ∀ x y : J → Fin w,
      φ (reinsert J (label J o y) (fun z =>
        portion S o a u v (splice c (label J o x) z))) = if x = y then 1 else 0 := by
  obtain ⟨φ,_,_,read⟩ := h.block_readout S ne J side locality
  refine ⟨φ,fun c pick x y => ?_⟩
  rw [← labels_equal (K := K) J o c pick x y,← read]
  congr 1
  funext z
  simp only [reinsert,LinearMap.coe_mk,AddHom.coe_mk,splice_install J c pick]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
