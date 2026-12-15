import DeltaCircuitAlgebraicComplexity.ValiantCrossNoZeroPair
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! The rank-one coordinate ring and the prime kernels obtained by setting selected variables to zero. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

namespace Bilinear

open MvPolynomial

variable {K I Q : Type} [Field K]

/-- The coordinates are formal products of two independent sets of variables. -/
def products (K I Q : Type) [Field K] :
    MvPolynomial (I × Q) K →ₐ[K] MvPolynomial (I ⊕ Q) K :=
  aeval fun z => X (.inl z.1) * X (.inr z.2)

abbrev Coords (K I Q : Type) [Field K] := ↥(products K I Q).range

def entry (i : I) (j : Q) : Coords K I Q :=
  (products K I Q).rangeRestrict (X (i,j))

theorem entry_val (i : I) (j : Q) :
    (entry i j : Coords K I Q).val = X (.inl i) * X (.inr j) := by
  change products K I Q (X (i,j)) = _
  rw [products,aeval_X]

theorem minor (i a : I) (j b : Q) :
    (entry i b : Coords K I Q) * entry a j = entry i j * entry a b := by
  apply Subtype.ext
  change (entry i b : Coords K I Q).val * (entry a j).val =
    (entry i j).val * (entry a b).val
  simp only [entry_val]
  ring

def mask (K : Type) [Field K] (s : Finset (I ⊕ Q)) :
    MvPolynomial (I ⊕ Q) K →ₐ[K] MvPolynomial (I ⊕ Q) K :=
  aeval fun i => if i ∈ s then 0 else X i

theorem mask_X (s : Finset (I ⊕ Q)) (i : I ⊕ Q) :
    mask K s (X i) = if i ∈ s then 0 else X i := aeval_X _ i

def cut (K : Type) [Field K] (s : Finset (I ⊕ Q)) : Ideal (Coords K I Q) :=
  RingHom.ker ((mask K s).comp (products K I Q).range.val)

instance cut_prime (s : Finset (I ⊕ Q)) : (cut K s).IsPrime := RingHom.ker_isPrime _

theorem mem_cut {s : Finset (I ⊕ Q)} {p : Coords K I Q} :
    p ∈ cut K s ↔ mask K s p.val = 0 := RingHom.mem_ker

theorem entry_cut (s : Finset (I ⊕ Q)) (i : I) (j : Q) :
    entry i j ∈ cut K s ↔ Sum.inl i ∈ s ∨ Sum.inr j ∈ s := by
  rw [mem_cut,entry_val,map_mul,mask_X,mask_X]
  by_cases h : Sum.inl i ∈ s <;> by_cases g : Sum.inr j ∈ s <;> simp [h,g,X_ne_zero]

theorem cut_mono {s t : Finset (I ⊕ Q)} (h : s ⊆ t) : cut K s ≤ cut K t := by
  have same : (mask K t).comp (mask K s) = mask K t := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases g : i ∈ s
    · simp [mask_X,g,h g]
    · simp [mask_X,g]
  intro p hp
  rw [mem_cut] at hp ⊢
  have eq := DFunLike.congr_fun same p.val
  rwa [AlgHom.comp_apply,hp,map_zero,eq_comm] at eq

end Bilinear

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
