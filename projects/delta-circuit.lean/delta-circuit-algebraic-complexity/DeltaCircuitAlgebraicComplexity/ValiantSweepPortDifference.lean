import DeltaCircuitAlgebraicComplexity.ValiantSweepFaultDifference

/-! Difference all individual ports against fixed replacement maps. Each pin
acts on just one side of every cut, so taking the difference does not
double its separated cost. Both ends of a junction are tested. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

abbrev Pin (d : ℕ) := Fin d × Bool

variable {W K I : Type} [Field K] {d b : ℕ} {c : Side} {u v : W → W}
  {F G : Ports W d → K}

def pin (u v : W → W) (i : Pin d) (z : Ports W d) : Ports W d :=
  (fun j => if (j,false) = i then u (z.1 j) else z.1 j,
   fun j => if (j,true) = i then v (z.2 j) else z.2 j)

def portDelta (u v : W → W) : List (Pin d) → (Ports W d → K) → Ports W d → K
  | [], f => f
  | i :: l, f => fun z => portDelta u v l f z - portDelta u v l f (pin u v i z)

def allPins (d : ℕ) := (univ : Finset (Pin d)).toList

theorem pin_join (u v : W → W) (c : Side) (i : Pin d) (x y : Ports W d) :
    pin u v i (join c x y) =
      if c (i.1.val + i.2.toNat) then join c x (pin u v i y)
      else join c (pin u v i x) y := by
  obtain ⟨i,b⟩ := i
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero] <;>
    split <;> rename_i h <;> apply Prod.ext <;> funext j <;>
    by_cases eq : j = i <;> simp [pin,join,eq,h]

theorem pin_separated (u v : W → W) (i : Pin d) (rep : Separated (cutTable c F) b) :
    Separated (cutTable c (fun z => F z - F (pin u v i z))) b := by
  obtain ⟨J,inst,l,r,sz,eq⟩ := rep
  change ∀ x y, F (join c x y) = ∑ j, l j x * r j y at eq
  by_cases h : c (i.1.val+i.2.toNat) = true
  · refine ⟨J,inst,l,fun j y => r j y - r j (pin u v i y),sz,?_⟩
    intro x y
    simp only [cutTable,pin_join,ite_eq_left h,eq,mul_sub,sum_sub_distrib]
  · refine ⟨J,inst,fun j x => l j x - l j (pin u v i x),r,sz,?_⟩
    intro x y
    simp only [cutTable,pin_join,ite_eq_right h,eq,sub_mul,sum_sub_distrib]

theorem portDelta_separated (u v : W → W) (l : List (Pin d)) (rep : Separated (cutTable c F) b) :
    Separated (cutTable c (portDelta u v l F)) b := by
  induction l with
  | nil => exact rep
  | cons i l ih => exact pin_separated u v i ih

theorem portDelta_sum (u v : W → W) (l : List (Pin d)) (f : I → Ports W d → K)
    (A : Finset I) (z : Ports W d) :
    portDelta u v l (subtotal f A) z = ∑ j ∈ A, portDelta u v l (f j) z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih => simp only [portDelta,ih,sum_sub_distrib]

theorem pin_comm (u v : W → W) (i j : Pin d) (z : Ports W d) :
    pin u v i (pin u v j z) = pin u v j (pin u v i z) := by
  apply Prod.ext <;> funext k <;> simp only [pin] <;> split_ifs <;> rfl

theorem portDelta_invariant (l : List (Pin d)) (i : Pin d)
    (blind : ∀ z, F (pin u v i z) = F z) (z : Ports W d) :
    portDelta u v l F (pin u v i z) = portDelta u v l F z := by
  induction l generalizing z with
  | nil => exact blind z
  | cons j l ih =>
    simp only [portDelta]
    rw [pin_comm u v j i,ih,ih]

theorem portDelta_blind {l : List (Pin d)} {i : Pin d} (hi : i ∈ l)
    (blind : ∀ z, F (pin u v i z) = F z) (z : Ports W d) :
    portDelta u v l F z = 0 := by
  induction l generalizing z with
  | nil => simp at hi
  | cons j l ih =>
    simp only [portDelta]
    rcases List.mem_cons.mp hi with rfl | h
    · exact sub_eq_zero.mpr (portDelta_invariant l _ blind z).symm
    · rw [ih h,ih h,sub_zero]

theorem portDelta_eq (l : List (Pin d)) (P : Ports W d → Prop)
    (stay : ∀ i z, P z → P (pin u v i z)) (agree : ∀ z, P z → F z = G z)
    (z : Ports W d) (hz : P z) :
    portDelta u v l F z = portDelta u v l G z := by
  induction l generalizing z with
  | nil => exact agree z hz
  | cons i l ih => simp only [portDelta,ih z hz,ih _ (stay i z hz)]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
