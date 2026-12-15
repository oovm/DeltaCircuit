import DeltaCircuitAlgebraicComplexity.ValiantSweepSignatureRotation

/-! Count only subtotals that are already hard before selecting a
tree. The same expansion and the same first group work for all budgets. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live ChoiceTree
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype Q] [Fintype J] {d p h L t n : ℕ}
  {c : Side} {f : J → Ports Q d → K} {l : J → J} {a b : Q}

def candidates (g : J → Ports Q d → K) (j : J) (c : Side) (n : ℕ) :=
  univ.filter fun k => k ≠ j ∧ Unfillable (g k) c n

def switches (F : Ports Q d → K) (n : ℕ) (e : Side) := ¬ Unfillable F e n

theorem route_rotation (test : RouteTest f l p L c) :
    let w := Fintype.card Q
    let g := original f l
    ∃ j, Unfillable (g j) c (w ^ groupExponent p p L) ∧
      Rotation g (candidates g j c (w^p)) (switches (g j) (w^p)) c L (w^p) := by
  obtain ⟨j,hard,all⟩ := test
  refine ⟨j,hard,fun T size ok => ?_⟩
  obtain ⟨k,ne,high⟩ := all T size ok
  refine ⟨k,?_,high⟩
  simp only [candidates,mem_filter,mem_univ,true_and]
  exact ⟨ne,high c (base c T)⟩

omit [Fintype J] [Fintype Q] in
theorem escape_codes {S : Finset J} {P : Side → Prop} (rotate : Rotation f S P c L n)
    (e : J → Side) (valid : ∀ k ∈ S, P (e k))
    (escape : ∀ k ∈ S, ¬ Unfillable (f k) (turnCut c (e k)) n) :
    L < (codeSet (fun v => v ∈ S.image e) d).card ∧
      (codeSet (fun v => v ∈ S.image e) d).card ≤ 2^(S.image e).card := by
  refine ⟨lt_of_not_ge (fun small => ?_),signature_bound _ _⟩
  have sub (v) (hv : v ∈ S.image e) : P v := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    exact valid k hk
  obtain ⟨k,hk,high⟩ := selected_signature rotate sub small
  exact escape k hk (high (fun x => x ⟨e k,mem_image.mpr ⟨k,hk,rfl⟩⟩))

def RotationLaw (g : J → Ports Q d → K) (c : Side) (p L : ℕ) :=
  let w := Fintype.card Q
  let n := w^p
  ∃ j, Unfillable (g j) c (w ^ groupExponent p p L) ∧
    let S := candidates g j c n
    let P := switches (g j) n
    Rotation g S P c L n ∧
    (∀ b, (∃ k ∈ S, Stays (g k) P c b n) ∨ L < b^S.card) ∧
    (∀ e : J → Side, (∀ k ∈ S, P (e k)) →
      (∀ k ∈ S, ¬ Unfillable (g k) (turnCut c (e k)) n) →
      L < (codeSet (fun v => v ∈ S.image e) d).card ∧
        (codeSet (fun v => v ∈ S.image e) d).card ≤ 2^(S.image e).card)

theorem rotation_law (test : RouteTest f l p L c) : RotationLaw (original f l) c p L := by
  obtain ⟨j,hard,rotate⟩ := route_rotation test
  exact ⟨j,hard,rotate,fixed_or_many rotate,escape_codes rotate⟩

def RotationTable (K : Type) [Field K] (d p h L t : ℕ) (a b : Q) : Prop :=
  let w := Fintype.card Q
  let m := mergeWidth (p+h) L
  ∃ (g : Atom d t → Ports Q d → K) (u : Atom d t → Atom d t), Pure g ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z) ∧
    Routed g m (w^h) u ∧ Exclusive g m (w^h) u ∧
    (∀ i, ∃ z, Off z ∧ original g u i z ≠ 0) ∧
    ∀ c, Route d m c → RotationLaw (original g u) c (p+h) L

theorem routed_rotation (table : RoutedTable K d p h L t a b) : RotationTable K d p h L t a b := by
  obtain ⟨g,u,pure,eq,paid,ex,live,test⟩ := table
  exact ⟨g,u,pure,eq,paid,ex,live,fun _ ok => rotation_law (test _ ok)⟩

theorem collapse_rotation (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ L h d W : ℕ, let p := 8*k+1; let m := mergeWidth (p+h) L
      1 ≤ L → m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W+12 < w ∧ allowance d t < w^p ∧
          ∀ a b : Fin w, RotationTable K d p h L t a b := by
  obtain ⟨k,all⟩ := collapse_routed_table small
  refine ⟨k,fun L h d W pos hd long => ?_⟩
  obtain ⟨w,t,wide,few,table⟩ := all L h d W pos hd long
  exact ⟨w,t,wide,few,fun a b => routed_rotation (table a b)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
