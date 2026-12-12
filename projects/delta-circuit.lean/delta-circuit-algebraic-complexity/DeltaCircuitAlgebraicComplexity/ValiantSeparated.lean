import Mathlib.LinearAlgebra.Matrix.Rank

/-! A two-party table is charged for the number of separated products.
The index type may vary between summands, including the empty sum. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open Matrix

variable {X Y K : Type} [Field K] {m n : ℕ} {f g : X → Y → K}

def Separated (f : X → Y → K) (n : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (u : A → X → K) (v : A → Y → K),
    Fintype.card A = n ∧ ∀ x y, f x y = ∑ i, u i x * v i y

namespace Separated

theorem zero : Separated (fun _ : X => fun _ : Y => (0 : K)) 0 :=
  ⟨Empty, inferInstance, fun e => e.elim, fun e => e.elim, by simp, by simp⟩

theorem single (u : X → K) (v : Y → K) : Separated (fun x y => u x * v y) 1 :=
  ⟨Unit, inferInstance, fun _ => u, fun _ => v, by simp, by simp⟩

theorem add (hf : Separated f m) (hg : Separated g n) :
    Separated (fun x y => f x y + g x y) (m+n) := by
  obtain ⟨A, iA, u, v, rfl, ef⟩ := hf
  obtain ⟨B, iB, l, r, rfl, eg⟩ := hg
  refine ⟨A ⊕ B, inferInstance, Sum.elim u l, Sum.elim v r, Fintype.card_sum, ?_⟩
  intro x y
  dsimp only
  rw [ef, eg, Fintype.sum_sum_type]
  rfl

theorem mul (hf : Separated f m) (hg : Separated g n) :
    Separated (fun x y => f x y * g x y) (m*n) := by
  obtain ⟨A, iA, u, v, rfl, ef⟩ := hf
  obtain ⟨B, iB, l, r, rfl, eg⟩ := hg
  refine ⟨A × B, inferInstance, fun z x => u z.1 x * l z.2 x,
    fun z y => v z.1 y * r z.2 y, Fintype.card_prod A B, ?_⟩
  intro x y
  dsimp only
  rw [ef, eg, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => mul_mul_mul_comm _ _ _ _)

theorem sum {I : Type} [Fintype I] {F : I → X → Y → K}
    (h : ∀ i, Separated (F i) n) :
    Separated (fun x y => ∑ i, F i x y) (Fintype.card I * n) := by
  classical
  suffices ∀ s : Finset I, Separated (fun x y => ∑ i ∈ s, F i x y) (s.card * n) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (zero (X := X) (Y := Y) (K := K))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul,
      Nat.add_comm (s.card * n)] using (h i).add ih

theorem rank_le [Fintype X] [Fintype Y] (hf : Separated f n) :
    (Matrix.of f).rank ≤ n := by
  obtain ⟨A, iA, u, v, rfl, ef⟩ := hf
  let L : Matrix X A K := Matrix.of fun x i => u i x
  let R : Matrix A Y K := Matrix.of v
  have eq : Matrix.of f = L * R := by
    ext x y
    rw [Matrix.mul_apply]
    exact ef x y
  rw [eq]
  exact (rank_mul_le_left L R).trans (rank_le_card_width L)

end Separated
end DeltaCircuit.AlgebraicComplexity.Valiant
