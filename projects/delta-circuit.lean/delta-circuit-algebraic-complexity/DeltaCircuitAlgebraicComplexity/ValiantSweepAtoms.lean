import DeltaCircuitAlgebraicComplexity.ValiantSweepIndependent

/-! Keep every product in the expansion as a separate column. On any
union of its blocks two evaluations may exchange sides without changing
their product. No cancellation within a profile is used here. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live Mixed Profile
open scoped Classical

variable {K Q : Type} [Field K] {d t : ℕ} {a b : Q}

abbrev Atom (d t : ℕ) := Σ i : Index d t, Fin (2^(design i).bits)

theorem atom_count (d t : ℕ) : Fintype.card (Atom d t) ≤ allowance d t := by
  simpa only [Atom,Fintype.card_sigma,Fintype.card_fin] using allowance_le d t

def Fits (i : Atom d t) (c : Side) := BlockCut.Respects c (design i.1).blocks

def Pure (g : Atom d t → Ports Q d → K) : Prop :=
  ∀ i c, Fits i c → Separated (fun x y => g i (join c x y)) 1

theorem atom_expansion (rep : ByProducts K (List.range (d+1)) a b t) :
    ∃ g : Atom d t → Ports Q d → K, Pure g ∧
      ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z := by
  obtain ⟨u,ok,eq⟩ := rep
  let g := fun (i : Atom d t) (z : Ports Q d) =>
    u ((stock d t).get i.1) i.2 (pick (input a b z))
  refine ⟨g,?_,?_⟩
  · intro i c h
    let base : Ports Q d := line (fun _ => a)
    exact BlockCut.product (read_local a b d c) base base (ok _ _) h
  · intro z
    rw [Fintype.sum_sigma]
    exact (eq _).trans (list_sum (stock d t) (fun s => ∑ j, u s j (pick (input a b z))))

theorem one_product {X Y : Type} {f : X → Y → K} (low : Separated f 1) :
    ∃ u : X → K, ∃ v : Y → K, ∀ x y, f x y = u x * v y := by
  obtain ⟨A,inst,u,v,size,eq⟩ := low
  obtain ⟨i,only⟩ := Fintype.card_eq_one_iff.mp size
  refine ⟨u i,v i,fun x y => ?_⟩
  rw [eq,sum_eq_single i]
  · intro j _ ne
    exact (ne (only j)).elim
  · simp

theorem atom_exchange {g : Atom d t → Ports Q d → K} (pure : Pure g)
    {i : Atom d t} {c : Side} (ok : Fits i c) (x y : Ports Q d) :
    g i (join c x y) * g i (join c y x) = g i x * g i y := by
  obtain ⟨u,v,h⟩ := one_product (pure i c ok)
  change ∀ x y, g i (join c x y) = u x * v y at h
  have same (z : Ports Q d) : join c z z = z := by ext j <;> simp [join]
  have diag (z) : g i z = u z * v z := by simpa only [same] using h z z
  rw [h x y,h y x,diag x,diag y]
  ring

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
