import DeltaCircuitAlgebraicComplexity.ValiantEarlierAction

/-! Discard the exceptional scores on every summand. This makes elimination
global, so a later row operation cannot revive a discarded contribution. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset
open scoped Classical

variable {X K : Type} [Field K] [Fintype X] {r : ℕ}

structure Region (X : Type) (total : X → ℤ) where
  mix : Mix X
  score : X → ℤ
  same : ∀ x, mix x x = x
  overwrite : ∀ x y z, mix (mix x y) z = mix x z
  localScore : ∀ x y, score (mix x y) = score x
  move : ∀ x u, score u < score x → total (mix u x) < total x

variable {total : X → ℤ} {P Q : Region X total}

def Inside (P Q : Region X total) : Prop :=
  (∀ x y z, P.mix (Q.mix x y) z = P.mix x z) ∧
  ∀ u x y, P.mix u (Q.mix x y) = Q.mix (P.mix u x) y

def Apart (P Q : Region X total) : Prop :=
  (∀ x y z, P.mix (Q.mix x y) z = P.mix y z) ∧
  ∀ u x y, P.mix u (Q.mix x y) = Q.mix x (P.mix u y)

def Cost (P : Region X total) (g : X → K) (r : ℕ) :=
  Separated (fun x y => g (P.mix x y)) r

def sweep (P : Region X total) (a : X) (B : Finset ℤ) (w : X → X → K)
    (g : X → K) (x : X) :=
  if P.score x ∈ B then 0 else act P.mix (fun z => w (P.mix z a)) g x

theorem step (P : Region X total) (a : X) {g : X → K} (h : Cost P g r) :
    ∃ (B : Finset ℤ) (w : X → X → K), B.card ≤ r ∧ sweep P a B w g = 0 ∧
      ∀ F : X → K, (∀ z, total z < 0 → F z = 0) →
        ∀ z, total z ≤ 0 → sweep P a B w F z = if P.score z ∈ B then 0 else F z := by
  obtain ⟨B,le,earlier⟩ := pivot_cover h P.score
  have one (x : X) : ∃ w : X → K, (∀ u, w u ≠ 0 → P.score u < P.score x) ∧
      (P.score x ∉ B → ∀ y, g (P.mix x y) = ∑ u, w u * g (P.mix u y)) := by
    by_cases miss : P.score x ∉ B
    · obtain ⟨w,lt,eq⟩ := coeffs (earlier x miss)
      exact ⟨w,lt,fun _ => eq⟩
    · exact ⟨fun _ => 0,by simp,fun m => (miss m).elim⟩
  choose w lt eq using one
  have dec : Decreases P.mix (fun z => w (P.mix z a)) total := by
    intro x u hn
    apply P.move
    simpa only [P.localScore] using lt (P.mix x a) u hn
  refine ⟨B,w,le,?_,?_⟩
  · funext x
    unfold sweep
    split
    · rfl
    · next miss =>
      apply sub_eq_zero.mpr
      simpa only [P.overwrite,P.same] using eq (P.mix x a) (by rwa [P.localScore]) x
  · intro F zero z hz
    unfold sweep
    rw [stable dec zero hz]

theorem preserve (compat : Inside P Q ∨ Apart P Q) {g : X → K}
    (h : Cost Q g r) (a : X) (B : Finset ℤ) (w : X → X → K) :
    Cost Q (sweep P a B w g) r := by
  obtain ⟨A,inst,u,v,n,eq⟩ := h
  change ∀ x y, g (Q.mix x y) = ∑ i, u i x * v i y at eq
  rcases compat with ⟨left,put⟩|⟨right,put⟩
  · refine ⟨A,inst,fun i => sweep P a B w (u i),v,n,?_⟩
    intro x y
    have key : P.score (Q.mix x y) = P.score x := by
      rw [← P.localScore (Q.mix x y) a,left,P.localScore]
    simp only [sweep,act,key,left,put,eq]
    split
    · simp
    · simp only [sub_mul,sum_sub_distrib,sum_mul,mul_sum,mul_assoc]
      rw [sum_comm (s := (univ : Finset X))]
  · refine ⟨A,inst,u,fun i => sweep P a B w (v i),n,?_⟩
    intro x y
    have key : P.score (Q.mix x y) = P.score y := by
      rw [← P.localScore (Q.mix x y) a,right,P.localScore]
    simp only [sweep,act,key,right,put,eq]
    split
    · simp
    · simp only [mul_sub,sum_sub_distrib,mul_sum]
      rw [sum_comm (s := (univ : Finset X))]
      simp only [mul_left_comm (w _ _) (u _ x)]

theorem sweep_sum {J : Type} (S : Finset J) (P : Region X total) (a : X)
    (B : Finset ℤ) (w : X → X → K) (g : J → X → K) (x : X) :
    sweep P a B w (fun z => ∑ i ∈ S, g i z) x = ∑ i ∈ S, sweep P a B w (g i) x := by
  simp only [sweep,act_sum]
  split <;> simp_all

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
