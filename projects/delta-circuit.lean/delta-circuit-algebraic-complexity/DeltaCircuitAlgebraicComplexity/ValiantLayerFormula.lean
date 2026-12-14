import DeltaCircuitAlgebraicComplexity.ValiantLayerHierarchy

/-!
The fixed-width hierarchy lies inside ordinary formulas. This simulation
uses the number of leaves after balancing, including the cost of every
copy of an affine label.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.LayerProgram
open MvPolynomial Finset LowDegree

variable {K : Type} [Field K] {r n : ℕ}

def budget (r n : ℕ) :=
  ((n+1)*(n+1)*2+2) * (2*(n+2))^(2*r)

theorem budget_bounded (r : ℕ) : Bounded (budget r) := by
  have h : Bounded (fun n => n+1) := ⟨1,1,fun n => by simp⟩
  have p : Bounded (fun n => (2*(n+2))^(2*r)) := by
    refine ⟨4^(2*r),2*r,fun n => ?_⟩
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  exact bounded_mul (bounded_add (bounded_mul (bounded_mul h h) (constant 2)) (constant 2)) p

theorem Term.formula {p : MvPolynomial (Vars n) K} (h : Term r p) :
    Formula p (budget r n) := by
  obtain ⟨k,hk,w,l,a,b,ord,rfl⟩ := h
  let t := Nat.log 2 (n+2) + 1
  have len : l.length = n+2 := ord.length_eq.trans (by simp [slots])
  have ht : l.length ≤ 2^t := by
    rw [len]
    exact (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le
  obtain ⟨j,tr,cost⟩ := run_cost w l a b t ht
  rw [Fintype.card_fin,Fintype.card_fin] at cost
  refine ⟨j,tr,cost.trans (Nat.mul_le_mul_left _ ?_)⟩
  have small : 2*k ≤ 2^(2*r) := (show 2*k ≤ 2*r by omega).trans Nat.lt_two_pow_self.le
  have cap : 2^t ≤ 2*(n+2) := by
    rw [show t = Nat.log 2 (n+2)+1 from rfl,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  calc
    _ ≤ (2^(2*r))^t := Nat.pow_le_pow_left small _
    _ = (2^t)^(2*r) := by rw [← pow_mul,← pow_mul,mul_comm (2*r)]
    _ ≤ _ := Nat.pow_le_pow_left cap _

def asFamily (p : Polys K) : Family K where
  vars := Vars
  finite _ := inferInstance
  poly := p

def Formulas (K : Type) [Field K] : Set (Polys K) := {p | asFamily p ∈ VF K}

theorem in_formulas : Width K r ⊆ Formulas K := by
  rintro p ⟨u,hu,all⟩
  have cost (n : ℕ) : Formula (p n) (u n * (budget r n + 1)) := by
    obtain ⟨m,q,le,t,eq⟩ := all n
    obtain ⟨j,tr,c⟩ := Formula.sum univ q (fun i _ => (t i).formula)
    rw [card_univ,Fintype.card_fin] at c
    rw [eq]
    exact ⟨j,tr,c.trans (Nat.mul_le_mul_right _ le)⟩
  have poly := bounded_mul hu (bounded_add (budget_bounded r) (constant 1))
  obtain ⟨a,d,cap⟩ := poly
  obtain ⟨b,e,deg⟩ := bounded_add (show Bounded (fun n => u n * (budget r n + 1))
    from ⟨a,d,cap⟩) (constant 1)
  refine ⟨⟨(family_in_vbp K).1.1, ⟨b,e,fun n => (cost n).degree_bound.trans (deg n)⟩⟩,
    a,d,fun n => ?_⟩
  obtain ⟨j,tr,c⟩ := cost n
  exact ⟨j,tr,c.trans (cap n)⟩

theorem strict_formulas (K : Type) [Field K] (r : ℕ) (hr : 0 < r) :
    Width K r ⊂ Formulas K :=
  ⟨in_formulas,fun reverse => lower K r hr (reverse (in_formulas (upper K r)))⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.LayerProgram
