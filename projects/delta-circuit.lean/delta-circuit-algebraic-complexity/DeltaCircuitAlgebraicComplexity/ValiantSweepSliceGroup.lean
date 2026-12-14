import DeltaCircuitAlgebraicComplexity.ValiantSweepChoiceFormula

/-! Only the sampled rows and columns have to be cheap.
This includes a sum of two groups read in transverse directions. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K I J : Type} [Field K] [Fintype I] [Fintype J]
  {d r s t : ℕ} {e c : Side} {f g : Ports Q d → K}

def SliceBound (c e : Side) (f : Ports Q d → K) (s : ℕ) :=
  ∀ b : Ports Q d, Separated (fun x y => f (join e b (join c x y))) s ∧
    Separated (fun x y => f (join e (join c x y) b)) s

theorem slice_turn (cost : Separated (cutTable (turnCut c e) g) t) :
    SliceBound c e g t := by
  intro b
  have turned := turned_recut cost
  have same : join c b b = b := by ext i <;> simp [join]
  constructor
  · convert pull_swap turned (fun y => (b,y)) (fun x => (x,b)) using 1
    funext x y
    simp only [recutTable,cutTable,flip,← commute_mix c e,same]
  · convert pull_table turned (fun x => (x,b)) (fun y => (b,y)) using 1
    funext x y
    simp only [recutTable,cutTable,flip,← commute_mix c e,same]

theorem slice_pair (left : Separated (cutTable c f) s)
    (right : Separated (cutTable (turnCut c e) g) t) :
    SliceBound c e (-(f + g)) (s+t) := by
  intro b
  have l := frozen (f := f) (c := c) left e b
  have h := slice_turn right b
  have neg := Separated.single (fun _ : Ports Q d => (-1 : K)) (fun _ : Ports Q d => (1 : K))
  constructor
  · simpa only [one_mul,mul_one,neg_one_mul,Pi.neg_apply,Pi.add_apply] using neg.mul (l.1.add h.1)
  · simpa only [one_mul,mul_one,neg_one_mul,Pi.neg_apply,Pi.add_apply] using neg.mul (l.2.add h.2)

theorem slice_table_cost (low : SliceBound c e f s)
    (p : I → Ports Q d) (q : J → Ports Q d) (w : J → I → K) :
    Separated (fun x y => sampleTable f e p q w (join c x y))
      (Fintype.card J * (Fintype.card I * s * s)) := by
  have row (j : J) (i : I) :
      Separated (fun x y => f (join e (p i) (join c x y)) * w j i) s := by
    have one := Separated.single (fun _ : Ports Q d => w j i) (fun _ : Ports Q d => (1 : K))
    simpa only [mul_one] using ((low (p i)).1.mul one)
  have col (j : J) := (Separated.sum (F := fun i x y =>
    f (join e (p i) (join c x y)) * w j i) (row j)).mul (low (q j)).2
  exact Separated.sum (F := fun j x y =>
    (∑ i, f (join e (p i) (join c x y)) * w j i) *
      f (join e (join c x y) (q j))) col

theorem slice_reconstruct [Fintype Q] (a : Q) {g : Ports Q d → K}
    (off : ∀ z, Off z → g z = f z)
    (full : Separated (fun x y => f (join e x y)) r)
    (low : SliceBound c e g s) :
    ∃ (U V : Finset (PathWord Q d)) (H : Ports Q d → K) (k : ℕ),
      U.card ≤ r ∧ V.card ≤ r ∧ k ≤ r * (r*s*s) ∧
      Separated (fun x y => H (join c x y)) k ∧
      ∀ z, stamp a e true z ∉ U → stamp a e false z ∉ V → H z = f z := by
  obtain ⟨A,D,iA,iD,p,q,w,pa,qd,eq⟩ := skeleton full
  let U := univ.image (fun i => stamp a e false (p i))
  let V := univ.image (fun j => stamp a e true (q j))
  refine ⟨U,V,sampleTable g e p q w,_,?_,?_,?_,slice_table_cost low p q w,?_⟩
  · exact card_image_le.trans (by rw [card_univ]; exact pa)
  · exact card_image_le.trans (by rw [card_univ]; exact qd)
  · exact Nat.mul_le_mul qd (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ pa))
  intro z left right
  have row (i) : g (join e (p i) z) = f (join e (p i) z) := by
    apply off
    by_contra good
    exact left (mem_image.mpr ⟨i,mem_univ _,stamp_match a _ _ good⟩)
  have col (j) : g (join e z (q j)) = f (join e z (q j)) := by
    apply off
    by_contra good
    exact right (mem_image.mpr ⟨j,mem_univ _,(stamp_match a _ _ good).symm⟩)
  have same : join e z z = z := by ext i <;> simp [join]
  simp only [sampleTable,row,col]
  simpa only [same] using (eq z z).symm

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
