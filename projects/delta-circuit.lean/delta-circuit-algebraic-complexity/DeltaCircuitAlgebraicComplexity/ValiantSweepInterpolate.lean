import DeltaCircuitAlgebraicComplexity.ValiantSweepTrace

/-! Rebuild on a second cut using only the wrong part. Outside two
lists of boundary words every lookup in the skeleton is off diagonal. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K I J : Type} [Field K] [Fintype I] [Fintype J]
  {d r s : ℕ} {e c : Side} {f : Ports Q d → K}

def sampleTable (f : Ports Q d → K) (e : Side) (p : I → Ports Q d)
    (q : J → Ports Q d) (w : J → I → K) (z : Ports Q d) :=
  ∑ j, (∑ i, f (join e (p i) z) * w j i) * f (join e z (q j))

theorem sample_table_cost (low : Separated (fun x y => f (join c x y)) s)
    (e : Side) (p : I → Ports Q d) (q : J → Ports Q d) (w : J → I → K) :
    Separated (fun x y => sampleTable f e p q w (join c x y))
      (Fintype.card J * (Fintype.card I * s * s)) := by
  have row (j : J) (i : I) :
      Separated (fun x y => f (join e (p i) (join c x y)) * w j i) s := by
    have one := Separated.single (fun _ : Ports Q d => w j i) (fun _ : Ports Q d => (1 : K))
    simpa only [mul_one] using ((frozen low e (p i)).1.mul one)
  have col (j : J) := (Separated.sum (F := fun i x y =>
    f (join e (p i) (join c x y)) * w j i) (row j)).mul (frozen low e (q j)).2
  exact Separated.sum (F := fun j x y =>
    (∑ i, f (join e (p i) (join c x y)) * w j i) *
      f (join e (join c x y) (q j))) col

theorem reconstruct_from [Fintype Q] (a : Q) {g : Ports Q d → K}
    (off : ∀ z, Off z → g z = f z)
    (full : Separated (fun x y => f (join e x y)) r)
    (low : Separated (fun x y => g (join c x y)) s) :
    ∃ (U V : Finset (PathWord Q d)) (H : Ports Q d → K) (k : ℕ),
      U.card ≤ r ∧ V.card ≤ r ∧ k ≤ r * (r*s*s) ∧
      Separated (fun x y => H (join c x y)) k ∧
      ∀ z, stamp a e true z ∉ U → stamp a e false z ∉ V → H z = f z := by
  obtain ⟨A,D,iA,iD,p,q,w,pa,qd,eq⟩ := skeleton full
  let U := univ.image (fun i => stamp a e false (p i))
  let V := univ.image (fun j => stamp a e true (q j))
  refine ⟨U,V,sampleTable g e p q w,_,?_,?_,?_,sample_table_cost low e p q w,?_⟩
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

def sampleWrong (f : Ports Q d → K) (e : Side) (p : I → Ports Q d)
    (q : J → Ports Q d) (w : J → I → K) (z : Ports Q d) :=
  sampleTable (wrongPart f) e p q w z

theorem sample_cost (low : Separated (fun x y => wrongPart f (join c x y)) s)
    (e : Side) (p : I → Ports Q d) (q : J → Ports Q d) (w : J → I → K) :
    Separated (fun x y => sampleWrong f e p q w (join c x y))
      (Fintype.card J * (Fintype.card I * s * s)) :=
  sample_table_cost low e p q w

theorem reconstruct [Fintype Q] (a : Q)
    (full : Separated (fun x y => f (join e x y)) r)
    (low : Separated (fun x y => wrongPart f (join c x y)) s) :
    ∃ (U V : Finset (PathWord Q d)) (H : Ports Q d → K) (k : ℕ),
      U.card ≤ r ∧ V.card ≤ r ∧ k ≤ r * (r*s*s) ∧
      Separated (fun x y => H (join c x y)) k ∧
      ∀ z, stamp a e true z ∉ U → stamp a e false z ∉ V → H z = f z :=
  reconstruct_from a (fun z bad => by simp [wrongPart,bad]) full low

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
