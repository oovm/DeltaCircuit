import DeltaCircuitAlgebraicComplexity.ValiantSweepRelabel
import DeltaCircuitAlgebraicComplexity.ValiantPackedCuts

/-! Simultaneous experiments on arbitrary cut tables. Each separated
product uses the same pair of short messages to recover its two inputs. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live EdgeProbe
open scoped Classical

variable {R Q W K : Type} [Field K] {d n : ℕ} {g : R → Cut} {c : Side}
  {F : Ports W d → K}

def assemble (d : ℕ) (enc : ℕ → (R → Q) → W) (z : R → ℕ → Q × Q) : Ports W d :=
  (fun i => enc i.val (fun k => (z k i.val).1),
   fun i => enc i.val (fun k => (z k (i.val+1)).2))

def packed (enc : ℕ → (R → Q) → W) (u : Q) (x y : Bundle Q d g) :=
  assemble d enc (fun k => read u u (g k) (x k) (y k))

def sampleWord (enc : ℕ → (R → Q) → W) (u : Q) (x : Bundle Q d g) :=
  (packed enc u x x).1

theorem packed_line (enc : ℕ → (R → Q) → W) (u : Q) (x : Bundle Q d g) :
    packed enc u x x = line (sampleWord enc u x) := by
  refine Prod.ext rfl ?_
  funext i
  simp [line,sampleWord,packed,assemble,EdgeProbe.read,port]

theorem packed_off {enc : ℕ → (R → Q) → W} (h : Faithful d g enc) (u : Q)
    {x y : Bundle Q d g} (ne : x ≠ y) : Off (packed enc u x y) := by
  intro same
  apply ne
  funext k
  funext ⟨i,hi⟩
  have lt := mem_range.mp (mem_filter.mp hi).1
  have eq := h i _ _ (congrFun same ⟨i,lt⟩) k hi
  cases ho : g k i <;> simp [EdgeProbe.read,port,hi,ho] at eq <;> first | exact eq | exact eq.symm

def receiver (enc : ℕ → (R → Q) → W) (u : Q) (c : Side) (v : Out Q d g c)
    (w : Back Q d g c) (x y : Bundle Q d g) :=
  assemble d enc (fun k => recover u u (g k) c (v k) (w k) (x k) (y k))

theorem receiver_join (enc : ℕ → (R → Q) → W) (u : Q) (c : Side)
    (v : Out Q d g c) (w : Back Q d g c) (x y : Bundle Q d g) :
    receiver enc u c v w x y = join c (receiver enc u c v w x x)
      (receiver enc u c v w y y) := by
  apply Prod.ext <;> funext i
  · cases h : c i.val <;> simp [join,receiver,assemble,recover,h]
  · cases h : c (i.val+1) <;> simp [join,receiver,assemble,recover,h]

variable [Fintype R] [Fintype Q]

theorem packed_read (enc : ℕ → (R → Q) → W) (u : Q) (g : R → Cut)
    (low : Separated (cutTable c F) n) :
    Separated (fun x y : Bundle Q d g => F (packed enc u x y))
      (n * Fintype.card Q ^ expense d g c) := by
  obtain ⟨A,inst,p,q,rfl,eq⟩ := low
  let D := fun (v : Out Q d g c) (w : Back Q d g c) x => receiver enc u c v w x x
  let M := fun i v w x y => p i (D v w x) * q i (D v w y)
  let left := fun x : Bundle Q d g => fun k => sendRow (g k) c (x k)
  let right := fun y : Bundle Q d g => fun k => sendCol (g k) c (y k)
  have cost (i : A) := coded (g := M i) left right
    (fun v w => Separated.single (p i ∘ D v w) (q i ∘ D v w))
  have budget : Fintype.card (Out Q d g c) * Fintype.card (Back Q d g c) =
      Fintype.card Q ^ expense d g c := by
    simp only [Out,Back,Fintype.card_pi,prod_const,card_univ,Fintype.card_coe,
      prod_pow_eq_pow_sum,expense,loss,sum_add_distrib,pow_add]
  have total := Separated.sum cost
  rw [budget] at total
  convert total using 1
  funext x y
  have exactQuery : receiver enc u c (left x) (right y) x y = packed enc u x y := by
    simp only [receiver,left,right,recovered,packed]
  rw [← exactQuery,receiver_join]
  exact eq _ _

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
