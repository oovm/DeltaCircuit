import DeltaCircuitAlgebraicComplexity.ValiantGridSeed

/-! A finite tree combines upper bounds on coordinates. An inexpensive
derivation of the normalization coordinate is a finite obstruction. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Pricing
open Set

inductive Rule (X : Type*) where
  | bound (x : X) (b : ℝ) (hb : 0 ≤ b)
  | scale (x y : X) (k : ℝ) (hk : 0 < k)
  | add (x y z : X)

variable {X : Type*} {R : Set (Rule X)} {x : X} {r : ℝ}

def Rule.holds (v : X → ℝ) : Rule X → Prop
  | .bound a b _ => v a ≤ b
  | .scale a b k _ => v b ≤ k * v a
  | .add a b c => v c ≤ v a + v b

inductive Derives (R : Set (Rule X)) : X → ℝ → Prop where
  | bound {a b hb} (h : Rule.bound a b hb ∈ R) : Derives R a b
  | scale {a b k hk t} (h : Rule.scale a b k hk ∈ R)
      (p : Derives R a t) : Derives R b (k*t)
  | add {a b c t u} (h : Rule.add a b c ∈ R)
      (p : Derives R a t) (q : Derives R b u) : Derives R c (t+u)

theorem Derives.nonneg (p : Derives R x r) : 0 ≤ r := by
  induction p with
  | @bound _ _ hb _ => exact hb
  | @scale _ _ _ hk _ _ _ ih => exact mul_nonneg hk.le ih
  | add _ _ _ ih jh => exact add_nonneg ih jh

theorem Derives.sound (p : Derives R x r) {v : X → ℝ}
    (h : ∀ q ∈ R, Rule.holds v q) : v x ≤ r := by
  induction p with
  | bound m => exact h _ m
  | @scale a b k hk t m _ ih =>
    exact le_trans (h _ m) (mul_le_mul_of_nonneg_left ih hk.le)
  | add m _ _ ih jh => exact le_trans (h _ m) (add_le_add ih jh)

theorem Derives.finite (p : Derives R x r) :
    ∃ u : Finset (Rule X), (↑u : Set (Rule X)) ⊆ R ∧ Derives (↑u) x r := by
  classical
  have lift {T U : Set (Rule X)} (incl : T ⊆ U) {a t} (ht : Derives T a t) :
      Derives U a t := by
    induction ht with
    | bound m => exact .bound (incl m)
    | scale m _ ih => exact .scale (incl m) ih
    | add m _ _ ih jh => exact .add (incl m) ih jh
  induction p with
  | @bound a b hb m =>
    exact ⟨{.bound a b hb},by simpa using m,.bound (hb := hb) (by simp)⟩
  | @scale a b k hk t m _ ih =>
    obtain ⟨u,hu,pu⟩ := ih
    refine ⟨insert (.scale a b k hk) u, ?_, .scale (hk := hk) (by simp) (lift ?_ pu)⟩
    · simpa only [Finset.coe_insert, insert_subset_iff] using And.intro m hu
    · exact fun _ hx => Finset.mem_insert_of_mem hx
  | @add a b c t u m _ _ ih jh =>
    obtain ⟨s,hs,ps⟩ := ih
    obtain ⟨v,hv,pv⟩ := jh
    refine ⟨insert (.add a b c) (s ∪ v), ?_, .add (by simp) (lift ?_ ps) (lift ?_ pv)⟩
    · rw [Finset.coe_insert, Finset.coe_union]
      exact insert_subset_iff.mpr ⟨m,union_subset hs hv⟩
    · exact fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
    · exact fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Pricing
