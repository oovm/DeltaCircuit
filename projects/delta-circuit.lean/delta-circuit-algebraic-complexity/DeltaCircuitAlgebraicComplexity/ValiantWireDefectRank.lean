import DeltaCircuitAlgebraicComplexity.ValiantWireShearReadout

/-! For an arbitrary cut group, use the rank of the observed defects
to choose pivots. The lower bound uses the original factors and the
original outside partners; the change of basis is internal to the proof. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

open Motion

theorem Preferred.original_test (h : Preferred penalty m o a u v)
    (S : Finset I) (C : I → I → K) (ok : Shear.Admissible S a C)
    (e : ↥S → E) (b d : ↥S → Fin w → K) (p : ↥S → Fin w)
    (back : ∀ i : ↥S, e i ∈ backwards (a i))
    (norm : ∀ i, ∑ t, d i t * b i t = 1)
    (borrow : ∀ i : ↥S, let D := Shear.defect (a i) o (e i) (p i) (b i)
      D (v i) = ∑ j ∈ univ \ S, C i j • D (v j)) :
    LinearIndependent K (fun i : ↥S => (outside S o a u v (fun _ => true)).mkQ
      (piece (a i) o (Shear.changeLeft (e i) (dyad (b i) (d i)) (u i)) (v i))) := by
  let U := Shear.left S C u
  let V := Shear.right S C v
  have opt : Preferred penalty m o a U V := h.shear S C ok
  let L := fun i : ↥S => Shear.changeLeft (e i) (dyad (b i) (d i)) (u i)
  have free := opt.pivots S (fun _ => true)
    (fun i => straight (a i) {e i}) (fun i => piece (a i) o (L i) (V i))
    (fun i => by rw [straight_width]; exact h.wide i)
    (fun i => by
      have gain := straight_gain (a i) {e i} (singleton_subset_iff.mpr (back i))
      rw [card_singleton] at gain
      omega)
    (fun i => ⟨L i,rfl⟩) (fun i => by
      have ui : U i = u i := ite_eq_left i.property
      have line : along (e i) (b i) (piece (a i) o (u i) (V i)) :=
        Shear.aligned (back i) _ _ (Shear.repaired S C i i.property
          (Shear.defect (a i) o (e i) (p i) (b i)) (borrow i))
      have low := turned (back i) line (norm i)
      rw [move,fixed line (norm i),sub_self,zero_add] at low
      unfold L
      rw [ui,Shear.readout (back i)]
      exact low)
  unfold U V at free
  rw [Shear.same_outside S C] at free
  simp_rw [Shear.same_readout S C ok] at free
  exact free

theorem Preferred.group_test (h : Preferred penalty m o a u v)
    (G : Finset I) (c : Ends E Bool) (same : ∀ j ∈ G, a j = c)
    (e : E) (back : e ∈ backwards c) (p : Fin w) (b : Fin w → K) :
    ∃ S ⊆ G, S.card + Shear.groupRank K G (fun j => Shear.defect c o e p b (v j)) = G.card ∧
      ∀ d : ↥S → Fin w → K, (∀ i, ∑ t, d i t * b t = 1) →
        LinearIndependent K (fun i : ↥S => (outside S o a u v (fun _ => true)).mkQ
          (piece (a i) o (Shear.changeLeft e (dyad b (d i)) (u i)) (v i))) := by
  obtain ⟨S,sub,count,C,supp,rep⟩ :=
    Shear.coefficients K G (fun j => Shear.defect c o e p b (v j))
  have ok : Shear.Admissible S a C := by
    intro i hi j _ ne
    exact supp i j (fun hj => ne ((same j hj).trans (same i (sub hi)).symm))
  refine ⟨S,sub,count,fun d norm => ?_⟩
  exact h.original_test S C ok (fun _ => e) (fun _ => b) d (fun _ => p)
    (fun i => by rw [same i (sub i.property)]; exact back) norm
    (fun i => by rw [same i (sub i.property)]; exact rep i i.property)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
