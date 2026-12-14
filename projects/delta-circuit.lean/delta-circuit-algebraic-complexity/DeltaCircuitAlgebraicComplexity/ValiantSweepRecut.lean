import DeltaCircuitAlgebraicComplexity.ValiantSweepPartnerFormula

/-! Read a table in two transverse directions. Interpolation uses
actual rows and columns, so the same error table works in every slice. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {X Y K : Type} [Field K] {r s t n : ℕ}

theorem pull_table {F : X → X → K} (cost : Separated F r) (u v : Y → X) :
    Separated (fun x y => F (u x) (v y)) r := by
  obtain ⟨I,inst,a,b,size,eq⟩ := cost
  exact ⟨I,inst,fun i x => a i (u x),fun i y => b i (v y),size,fun x y => eq _ _⟩

theorem pull_swap {F : X → X → K} (cost : Separated F r) (u v : Y → X) :
    Separated (fun x y => F (u y) (v x)) r := by
  obtain ⟨I,inst,a,b,size,eq⟩ := cost
  refine ⟨I,inst,fun i x => b i (v x),fun i y => a i (u y),size,?_⟩
  intro x y
  dsimp only
  rw [eq]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem table_difference {F G : X → X → K}
    (small : Separated (F + G) n) (other : Separated G t) : Separated F (n+t) := by
  have neg := (Separated.single (fun _ : X => (-1 : K)) (fun _ : X => (1 : K))).mul other
  rw [one_mul] at neg
  simpa only [Pi.add_apply,mul_one,neg_one_mul,add_neg_cancel_right] using small.add neg

def recutTable (u v : X → X → X) (F : X → X → K) (p q : X × X) :=
  F (u p.1 q.1) (v p.2 q.2)

theorem recut_bound [Fintype X] {u v : X → X → X} {F : X → X → K}
    (hu : ∀ x, u x x = x) (hv : ∀ y, v y y = y)
    (second : Separated (recutTable u v F) r)
    (rows : ∀ p, Separated (fun x y => recutTable u v F p (x,y)) s)
    (cols : ∀ q, Separated (fun x y => recutTable u v F (x,y) q) t) :
    ∃ k, k ≤ r * (r*s*t) ∧ Separated F k := by
  obtain ⟨A,D,iA,iD,p,q,w,pa,qd,eq⟩ := skeleton second
  have row (j : D) (i : A) :
      Separated (fun x y => recutTable u v F (p i) (x,y) * w j i) s := by
    have one := Separated.single (fun _ : X => w j i) (fun _ : X => (1 : K))
    simpa only [mul_one] using (rows (p i)).mul one
  let H := fun (j : D) (x y : X) =>
    (∑ i, recutTable u v F (p i) (x,y) * w j i) * recutTable u v F (x,y) (q j)
  have cost (j : D) : Separated (H j) (Fintype.card A * s * t) :=
    (Separated.sum (F := fun i x y => recutTable u v F (p i) (x,y) * w j i) (row j)).mul
      (cols (q j))
  have back : F = fun x y => ∑ j, H j x y := by
    funext x y
    have z := eq (x,y) (x,y)
    have same : recutTable u v F (x,y) (x,y) = F x y := by simp [recutTable,hu,hv]
    rw [same] at z
    exact z
  rw [back]
  exact ⟨_,Nat.mul_le_mul qd (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ pa)),
    Separated.sum (F := H) cost⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
