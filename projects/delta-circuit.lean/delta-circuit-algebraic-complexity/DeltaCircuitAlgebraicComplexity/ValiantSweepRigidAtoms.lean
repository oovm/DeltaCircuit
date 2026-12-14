import DeltaCircuitAlgebraicComplexity.ValiantSweepBoxFormula

/-! Choose one relation among the original atoms, not grouped profiles.
Its support is fixed before any measurement cut is selected. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype J] [Fintype Q] {a b : Q} {d m n t : ℕ}

def scaleAtoms (g : J → Ports Q d → K) (v : J → K) (i : J) (z : Ports Q d) := v i * g i z

theorem rigid_diagonal {g : J → Ports Q d → K}
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z)
    (hd : m ≤ d) (few : Fintype.card J * n < Fintype.card Q ^ m) :
    ∃ p v, Rigid g Off ∅ 0 p v ∧ Thick (combine g v) m n := by
  obtain ⟨E,F,u,size,_,rigid,_,rebuild⟩ := modes g Off 0 (by
    intro z off
    rw [← eq,diagonal_input,ite_eq_right off])
  have empty : E = ∅ := card_eq_zero.mp (by simpa using size)
  subst E
  let A := fun p => live line (combine g (u p))
  have cover : (univ : Finset (PathWord Q d)) ⊆ F.biUnion A := by
    intro x _
    have nz : ∑ p ∈ F, combine g (u p) (line x) ≠ 0 := by
      rw [rebuild,← eq,diagonal_input,ite_eq_left (show (line x).1 = (line x).2 from rfl)]
      exact one_ne_zero
    obtain ⟨p,hp,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
  by_contra no
  have bound (p) (hp : p ∈ F) : (A p).card ≤ n * Fintype.card Q ^ (d-m) :=
    le_of_not_gt fun h => no ⟨p,u p,rigid p hp,h⟩
  have cnt := (card_le_card cover).trans (card_biUnion_le_card_mul F A _ bound)
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,← mul_assoc] at cnt
  let _ : Nonempty Q := ⟨a⟩
  have low := (Nat.mul_le_mul_right n (card_le_univ F)).trans_lt few
  have gap := Nat.mul_lt_mul_of_pos_right low (pow_pos (Fintype.card_pos (α := Q)) (d-m))
  rw [← pow_add,Nat.add_sub_of_le hd] at gap
  exact gap.not_ge cnt

omit [Fintype Q] in
theorem weighted_pure {g : Atom d t → Ports Q d → K} (pure : Pure g)
    (v : Atom d t → K) : Pure (scaleAtoms g v) := by
  intro i c fits
  have const := Separated.single (fun _ : Ports Q d => v i) (fun _ : Ports Q d => (1 : K))
  simpa only [scaleAtoms,mul_one,one_mul] using const.mul (pure i c fits)

theorem rigid_atom_source {g : Atom d t → Ports Q d → K} (pure : Pure g)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z)
    (hd : m ≤ d) (pos : 1 ≤ n)
    (few : let G := Fintype.card (Atom d t); G * completionBudget G n < Fintype.card Q ^ m) :
    ∃ p v, Rigid g Off ∅ 0 p v ∧
      Thick (combine g v) m (completionBudget (Fintype.card (Atom d t)) n) ∧
      UnfillableSource (scaleAtoms g v) m n := by
  obtain ⟨p,v,rigid,many⟩ := rigid_diagonal eq hd few
  refine ⟨p,v,rigid,many,?_⟩
  by_contra no
  unfold UnfillableSource at no
  push Not at no
  choose c fits root large miss using no
  have quiet (z) (bad : Off z) : ∑ i, scaleAtoms g v i z = 0 :=
    rigid.2.1 z bad (notMem_empty _)
  obtain ⟨i,j,ne,high⟩ := quiet_pair a quiet (fun i => weighted_pure pure v i (c i) (fits i))
    root large pos many
  exact miss i j ne high

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
