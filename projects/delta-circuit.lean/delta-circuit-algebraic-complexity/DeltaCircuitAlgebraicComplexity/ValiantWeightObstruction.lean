import DeltaCircuitAlgebraicComplexity.ValiantWeightFilter
import DeltaCircuitAlgebraicComplexity.ValiantRobustLayer
import DeltaCircuitAlgebraicComplexity.ValiantCoefficientTests

/-!
The candidate may choose its own bounded weight equation after the length
has been fixed. It still has to answer all tests left inside the fiber.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial Finset LowDegree

variable {K σ : Type} [Field K] {p q : MvPolynomial σ K} {s D W k : ℕ}

namespace WeightFilter

structure Test (p : MvPolynomial σ K) (D W : ℕ) where
  weight : σ → ℕ
  level : ℕ
  bound : ∀ j, weight j ≤ W
  range : level ≤ D*W
  valid : ∀ d : σ →₀ ℕ, d.degree = D → p.coeff d ≠ 0 → Finsupp.weight weight d = level

def Test.errors (T : Test p D W) (q : MvPolynomial σ K) :=
  (Repair.errors p q D).filter fun d => Finsupp.weight T.weight d = T.level

theorem Test.recover [Infinite K] (T : Test p D W) (hq : Formula q s)
    (few : (T.errors q).card ≤ k) :
    ∃ r, Formula r ((D*W+1)*(2*(s+k*(D+1)+1)+3)) ∧
      ∀ d : σ →₀ ℕ, d.degree = D → r.coeff d = p.coeff d := by
  have deg (d) (h : d ∈ T.errors q) : d.degree ≤ D :=
    ((Repair.mem_errors d).mp (mem_filter.mp h).1).1.le
  obtain ⟨q',⟨j,tree,cost⟩,hit,keep⟩ := Repair.overwrite hq p _ deg
  have hq' : Formula q' (s+k*(D+1)+1) := ⟨j,tree,cost.trans
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ few) _) _)⟩
  refine restore hq' T.weight T.bound T.range T.valid ?_
  intro d hd hw
  by_cases he : d ∈ T.errors q
  · exact hit d he
  · rw [keep d he]
    exact not_ne_iff.mp fun ne => he (mem_filter.mpr ⟨(Repair.mem_errors d).mpr ⟨hd,ne⟩,hw⟩)

theorem Test.fit_exterior [Infinite K] (T : Test p D W) (hq : Formula q s)
    (pos : ∀ d : σ →₀ ℕ, d.degree = D → p.coeff d ≠ 0 → q.coeff d = p.coeff d) :
    ∃ r, Formula r ((D*W+1)*(2*s+3)) ∧ ∀ d : σ →₀ ℕ, d.degree = D →
      (p.coeff d ≠ 0 ∨ Finsupp.weight T.weight d ≠ T.level) → r.coeff d = p.coeff d := by
  let v : Fin (D*W+1) ↪ K := ⟨fun j => Infinite.natEmbedding K j.val,
    fun _ _ eq => Fin.ext ((Infinite.natEmbedding K).injective eq)⟩
  obtain ⟨r, cost, read⟩ := filter hq T.weight v ⟨T.level, Nat.lt_succ_of_le T.range⟩
  refine ⟨r,cost,fun d hd h => ?_⟩
  have small := WeightFilter.bound T.weight T.bound d
  rw [hd] at small
  rw [read d (Nat.lt_succ_of_le small)]
  rcases h with ne | ne
  · exact (ite_eq_left (T.valid d hd ne)).trans (pos d hd ne)
  · exact (ite_eq_right ne).trans (not_ne_iff.mp (mt (T.valid d hd) ne)).symm

end WeightFilter

namespace Chain

def InteriorHard (K : Type) [Field K] : Prop :=
  ∀ u v W : ℕ → ℕ, Bounded u → Bounded v → Bounded W → ∃ n,
    ∀ q : MvPolynomial (Vars n) K, Formula q (u n) →
      ∀ T : WeightFilter.Test (squareEntry K n) (n+2) (W n), v n < (T.errors q).card

theorem interior_iff [Infinite K] : InteriorHard K ↔ Hard K := by
  constructor
  · intro hard a d
    obtain ⟨n, fail⟩ := hard (fun n => a*(n+1)^d) _ _ ⟨a,d,fun _ => le_rfl⟩
      (constant 0) (constant 0)
    refine ⟨n, ?_⟩
    rintro ⟨q,hq,ok⟩
    let T : WeightFilter.Test (squareEntry K n) (n+2) 0 :=
      ⟨fun _ => 0, 0, fun _ => le_rfl, Nat.zero_le _, fun d _ _ => by
        simp [Finsupp.weight_apply]⟩
    obtain ⟨x,hx⟩ := card_pos.mp (fail q hq T)
    obtain ⟨deg,ne⟩ := (Repair.mem_errors x).mp (mem_filter.mp hx).1
    exact ne (ok x deg)
  · intro hard u v W hu hv hw
    have D : Bounded (fun n => n+2) := ⟨2,1,fun n => by simp only [pow_one]; omega⟩
    have repair := bounded_add (bounded_add hu (bounded_mul hv (bounded_add D (constant 1))))
      (constant 1)
    obtain ⟨a,d,le⟩ := bounded_mul (bounded_add (bounded_mul D hw) (constant 1))
      (bounded_add (bounded_mul (constant 2) repair) (constant 3))
    obtain ⟨n,fail⟩ := hard a d
    refine ⟨n,fun q hq T => lt_of_not_ge fun few => ?_⟩
    obtain ⟨r,⟨j,tree,cost⟩,ok⟩ := T.recover hq few
    exact fail ⟨r,⟨j,tree,cost.trans (le n)⟩,ok⟩

theorem strict_iff_interior (K : Type) [Field K] [Infinite K] :
    VF K ⊂ VBP K ↔ InteriorHard K := (strict_iff_hard K).trans interior_iff.symm

end Chain
end DeltaCircuit.AlgebraicComplexity.Valiant
