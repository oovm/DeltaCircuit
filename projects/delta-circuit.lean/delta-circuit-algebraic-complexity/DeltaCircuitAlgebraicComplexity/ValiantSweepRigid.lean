import DeltaCircuitAlgebraicComplexity.ValiantSweepModes

/-! Keep a single relation with enough diagonal mass to force a crossing
for every cut assignment. Its support is chosen before these assignments. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype J] [Fintype Q] {d m n : ℕ} {a b : Q}
  {g : J → Ports Q d → K} {c : J → Side} {r : J → ℕ} {E : Finset (Ports Q d)}
  {v : J → K} {p : J}

def used (v : J → K) := univ.filter fun i => v i ≠ 0

def Heavy (g : J → Ports Q d → K) (r : J → ℕ) (m n : ℕ) (v : J → K) : Prop :=
  ((∑ i, r i) + Fintype.card J ^ 2 * n) * Fintype.card Q ^ (d-m) <
    (live line (combine g v)).card

theorem choose_rigid
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (hd : m ≤ d)
    (few : Fintype.card J * ((∑ j, r j) + Fintype.card J ^ 2 * n) < Fintype.card Q ^ m) :
    ∃ E p v, E.card ≤ Fintype.card J * n ∧ (∀ z ∈ E, Off z) ∧
      Rigid g Off E n p v ∧ Heavy g r m n v := by
  obtain ⟨E,F,u,size,wrong,rigid,_,rebuild⟩ := modes g Off n (by
    intro z off
    rw [← eq,diagonal_input,ite_eq_right off])
  let A := fun p => live line (combine g (u p))
  have cover : (univ : Finset (PathWord Q d)) ⊆ F.biUnion A := by
    intro x _
    have nz : ∑ p ∈ F, combine g (u p) (line x) ≠ 0 := by
      rw [rebuild,← eq,diagonal_input,ite_eq_left (show (line x).1 = (line x).2 from rfl)]
      exact one_ne_zero
    obtain ⟨p,hp,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
  have cnt := card_le_univ F
  by_contra no
  let R := (∑ j, r j) + Fintype.card J ^ 2 * n
  have bound (p) (hp : p ∈ F) : (A p).card ≤ R * Fintype.card Q ^ (d-m) :=
    le_of_not_gt fun h => no ⟨E,p,u p,size.trans (Nat.mul_le_mul_right n cnt),wrong,rigid p hp,h⟩
  have all := (card_le_card cover).trans (card_biUnion_le.trans
    (sum_le_card_nsmul F (fun p => (A p).card) _ bound))
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,smul_eq_mul,← mul_assoc] at all
  let _ : Nonempty Q := ⟨a⟩
  have low := (Nat.mul_le_mul_right R cnt).trans_lt few
  have h := Nat.mul_lt_mul_of_pos_right low (pow_pos (Fintype.card_pos (α := Q)) (d-m))
  rw [← pow_add,Nat.add_sub_of_le hd] at h
  exact h.not_ge all

theorem rigid_cross (base : Q) (size : E.card ≤ Fintype.card J * n)
    (wrong : ∀ z ∈ E, Off z) (rigid : Rigid g Off E n p v) (big : Heavy g r m n v)
    (root : ∀ i, c i 0 = true)
    (cost : ∀ j, Separated (fun x y => g j (join (c j) x y)) (r j))
    (large : ∀ j, m ≤ (boundary (c j) d).card) : Meets (used v) d c := by
  let f := fun i z => v i * g i z
  have eq : subtotal f (used v) = combine g v := by
    funext z
    apply sum_subset (subset_univ _)
    intro i hi miss
    have zero : v i = 0 := by
      by_contra nz
      exact miss (mem_filter.mpr ⟨hi,nz⟩)
    simp [f,zero]
  have low (j) : Separated (fun x y => f j (join (c j) x y)) (r j) := by
    have one := Separated.single (fun _ : Ports Q d => v j) (fun _ : Ports Q d => (1 : K))
    simpa only [mul_one,one_mul,f] using one.mul (cost j)
  apply must_cross (g := f) (n := 0) (B := Fintype.card J * n) base _ root low large
  refine ⟨?_,E,by simpa using size,wrong,?_⟩
  · unfold Rich
    rw [eq]
    apply lt_of_le_of_lt _ big
    apply Nat.mul_le_mul_right
    apply (sum_le_sum_of_subset (subset_univ (used v))).trans
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_assoc,← sq]
  · rw [eq]
    exact rigid.2.1

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
