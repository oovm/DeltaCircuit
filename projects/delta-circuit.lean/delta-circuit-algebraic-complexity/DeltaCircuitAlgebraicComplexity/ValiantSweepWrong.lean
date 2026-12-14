import DeltaCircuitAlgebraicComplexity.ValiantSweepPartner

/-! Reconstruct a diagonal test from wrong inputs only. Freezing one
side of a splice commutes with any other cut of the port coordinates. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K : Type} [Field K] {d r : ℕ} {c e : Side} {f : Ports Q d → K}

def wrongPart (f : Ports Q d → K) (z : Ports Q d) := if Off z then f z else 0

theorem commute_mix (c e : Side) (x y u v : Ports Q d) :
    join e (join c x y) (join c u v) = join c (join e x u) (join e y v) := by
  apply Prod.ext <;> funext i
  · cases h : c i.val <;> cases l : e i.val <;> simp [join,h,l]
  · cases h : c (i.val+1) <;> cases l : e (i.val+1) <;> simp [join,h,l]

theorem frozen (low : Separated (fun x y => f (join c x y)) r)
    (e : Side) (b : Ports Q d) :
    Separated (fun x y => f (join e b (join c x y))) r ∧
    Separated (fun x y => f (join e (join c x y) b)) r := by
  obtain ⟨A,inst,u,v,size,eq⟩ := low
  change ∀ x y, f (join c x y) = ∑ i, u i x * v i y at eq
  have same : join c b b = b := by ext i <;> simp [join]
  constructor
  · refine ⟨A,inst,fun i x => u i (join e b x),fun i y => v i (join e b y),size,?_⟩
    intro x y
    simpa only [← commute_mix c e b b x y,same] using eq (join e b x) (join e b y)
  · refine ⟨A,inst,fun i x => u i (join e x b),fun i y => v i (join e y b),size,?_⟩
    intro x y
    simpa only [← commute_mix c e x y b b,same] using eq (join e x b) (join e y b)

def pairRead (f : Ports Q d → K) (e : Side) (b z : Ports Q d) :=
  wrongPart f (join e b z) * wrongPart f (join e z b)

def diagRead (f : Ports Q d → K) (e : Side) (b z : Ports Q d) :=
  pairRead f e b z * (pairRead f e b z + (-f b) * wrongPart f z)

def readCost (r : ℕ) := (r*r) * (r*r+r)

theorem diag_cost (low : Separated (fun x y => wrongPart f (join c x y)) r)
    (e : Side) (b : Ports Q d) :
    Separated (fun x y => diagRead f e b (join c x y)) (readCost r) := by
  obtain ⟨left,right⟩ := frozen low e b
  have pair := left.mul right
  have neg : Separated (fun x y => (-f b) * wrongPart f (join c x y)) r := by
    have one := Separated.single (fun _ : Ports Q d => -f b) (fun _ : Ports Q d => (1 : K))
    simpa only [mul_one,one_mul] using one.mul low
  exact pair.mul (pair.add neg)

theorem diag_zero (exchange : ∀ x y, f (join e x y) * f (join e y x) = f x * f y)
    (b z : Ports Q d) (off : Off z) : diagRead f e b z = 0 := by
  by_cases l : Off (join e b z)
  · by_cases h : Off (join e z b)
    · simp only [diagRead,pairRead,wrongPart,ite_eq_left l,ite_eq_left h,ite_eq_left off,
        exchange b z,neg_mul,add_neg_cancel,mul_zero]
    · simp [diagRead,pairRead,wrongPart,h]
  · simp [diagRead,pairRead,wrongPart,l]

theorem splice_off (x y : PathWord Q d) {i : Fin d} (hi : i ∈ across d e) (ne : x i ≠ y i) :
    Off (join e (line x) (line y)) := by
  intro eq
  have at_i := congrFun eq i
  have diff := (mem_filter.mp hi).2
  cases l : e i.val <;> cases h : e (i.val+1) <;>
    simp [join,line,l,h,ne,Ne.symm ne] at at_i diff

theorem diag_keeps (exchange : ∀ x y, f (join e x y) * f (join e y x) = f x * f y)
    (x y : PathWord Q d) (base : f (line x) ≠ 0) (hit : f (line y) ≠ 0)
    {i : Fin d} (hi : i ∈ across d e) (ne : x i ≠ y i) :
    diagRead f e (line x) (line y) ≠ 0 := by
  have l := splice_off x y hi ne
  have h := splice_off y x hi (Ne.symm ne)
  have diag : ¬ Off (line y) := fun t => t rfl
  simp only [diagRead,pairRead,wrongPart,ite_eq_left l,ite_eq_left h,ite_eq_right diag,
    exchange (line x) (line y),mul_zero,add_zero]
  exact mul_ne_zero (mul_ne_zero base hit) (mul_ne_zero base hit)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
