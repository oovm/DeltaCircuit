import DeltaCircuitAlgebraicComplexity.ValiantRowPivots

/-! A row operation is chosen once for all columns. Its off-diagonal
coefficients only move to strictly lower total scores. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset
open scoped Classical

variable {X Y K : Type} [Field K] [Fintype X] {s : X → ℤ}
  {f : X → Y → K} {x : X} {r : ℕ}

theorem coeffs (mem : f x ∈ Earlier s f x) :
    ∃ w : X → K, (∀ u, w u ≠ 0 → s u < s x) ∧
      ∀ y, f x y = ∑ u, w u * f u y := by
  suffices ∀ v ∈ Earlier s f x, ∃ w : X → K, (∀ u, w u ≠ 0 → s u < s x) ∧
      ∀ y, v y = ∑ u, w u * f u y from this _ mem
  intro v hv
  unfold Earlier at hv
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,ha,rfl⟩ := hz
    refine ⟨fun u => if u = a then 1 else 0,fun u h => ?_,fun y => by simp⟩
    by_cases e : u = a
    · exact e.symm ▸ (show s a < s x from ha)
    · simp [e] at h
  | zero => exact ⟨fun _ => 0,by simp,by simp⟩
  | add v z _ _ ih jh =>
    obtain ⟨w,hw,ew⟩ := ih
    obtain ⟨t,ht,et⟩ := jh
    refine ⟨fun u => w u + t u,fun u h => ?_,fun y => ?_⟩
    · by_cases e : w u = 0
      · exact ht u (by simpa [e] using h)
      · exact hw u e
    · simp only [Pi.add_apply,ew,et,add_mul,sum_add_distrib]
  | smul a v _ ih =>
    obtain ⟨w,hw,ew⟩ := ih
    exact ⟨fun u => a * w u,fun u h => hw u (right_ne_zero_of_mul h),
      fun y => by simp only [Pi.smul_apply,smul_eq_mul,ew,mul_sum,mul_assoc]⟩

abbrev Mix (X : Type) := X → X → X

def act (P : Mix X) (w : X → X → K) (g : X → K) (x : X) :=
  g x - ∑ u, w x u * g (P u x)

def Decreases (P : Mix X) (w : X → X → K) (total : X → ℤ) : Prop :=
  ∀ x u, w x u ≠ 0 → total (P u x) < total x

theorem eliminate {P : Mix X} {g : X → K} (same : ∀ z, P z z = z)
    (h : Separated (fun u z => g (P u z)) r)
    {total : X → ℤ} (move : ∀ z u, s u < s z → total (P u z) < total z) :
    ∃ (B : Finset ℤ) (w : X → X → K), B.card ≤ r ∧ Decreases P w total ∧
      ∀ z, s z ∉ B → act P w g z = 0 := by
  obtain ⟨B,le,earlier⟩ := pivot_cover h s
  have one (z : X) : ∃ w : X → K, (∀ u, w u ≠ 0 → s u < s z) ∧
      (s z ∉ B → g z = ∑ u, w u * g (P u z)) := by
    by_cases miss : s z ∉ B
    · obtain ⟨w,lt,eq⟩ := coeffs (earlier z miss)
      exact ⟨w,lt,fun _ => by simpa only [same] using eq z⟩
    · exact ⟨fun _ => 0,by simp,fun m => (miss m).elim⟩
  choose w lt eq using one
  exact ⟨B,w,le,fun z u hn => move z u (lt z u hn),fun z hz => sub_eq_zero.mpr (eq z hz)⟩

theorem stable {P : Mix X} {w : X → X → K} {total : X → ℤ} (dec : Decreases P w total)
    {g : X → K} (zero : ∀ z, total z < 0 → g z = 0) (hx : total x ≤ 0) :
    act P w g x = g x := by
  unfold act
  rw [sub_eq_self]
  apply sum_eq_zero
  intro u _
  by_cases e : w x u = 0
  · exact mul_eq_zero_of_left e _
  · exact mul_eq_zero_of_right _ (zero _ ((dec x u e).trans_le hx))

theorem act_sum {J : Type} (S : Finset J) (P : Mix X) (w : X → X → K) (g : J → X → K)
    (x : X) : act P w (fun z => ∑ i ∈ S, g i z) x = ∑ i ∈ S, act P w (g i) x := by
  simp only [act,mul_sum,sum_sub_distrib]
  rw [sum_comm (s := univ)]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
