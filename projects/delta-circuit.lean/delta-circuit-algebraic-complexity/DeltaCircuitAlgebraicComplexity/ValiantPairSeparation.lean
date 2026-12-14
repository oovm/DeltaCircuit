import DeltaCircuitAlgebraicComplexity.ValiantPairRank

/-!
A single family of ordinary formulas escapes the union over all fixed
widths. The family and the coefficient addresses are independent of the
width, the summands, and their respective orders.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Paired
open MvPolynomial Address LayerProgram LowDegree

def pairFamily (K : Type) [Field K] : Polys K :=
  fun n => poly K (Fin (n+1)) (slots n)

def pairBudget (n : ℕ) := (n+2)*(2*(n+1)^3 + (n+1)^2 + 1)

theorem pair_bounded : Bounded pairBudget := by
  have h : Bounded (fun n => n+1) := ⟨1,1,fun n => by simp⟩
  have p (k : ℕ) : Bounded (fun n => (n+1)^k) := ⟨1,k,fun n => by simp⟩
  have len := bounded_add h (constant 1)
  exact bounded_mul len
    (bounded_add (bounded_add (bounded_mul (constant 2) (p 3)) (p 2)) (constant 1))

theorem small (K : Type) [Field K] (n : ℕ) : Formula (pairFamily K n) (pairBudget n) := by
  simpa [pairFamily,pairBudget,slots] using cost K (Fin (n+1)) (slots n)

theorem upper (K : Type) [Field K] : pairFamily K ∈ Formulas K := by
  obtain ⟨a,d,cap⟩ := pair_bounded
  obtain ⟨b,e,deg⟩ := bounded_add pair_bounded (constant 1)
  refine ⟨⟨(family_in_vbp K).1.1, ⟨b,e,fun n => (small K n).degree_bound.trans (deg n)⟩⟩,
    a,d,fun n => ?_⟩
  obtain ⟨j,tr,c⟩ := small K n
  exact ⟨j,tr,c.trans (cap n)⟩

theorem even_bounded {u : ℕ → ℕ} (hu : Bounded u) : Bounded (fun t => u (2*t)) := by
  obtain ⟨a,d,cap⟩ := hu
  refine ⟨a*2^d,d,fun t => (cap (2*t)).trans ?_⟩
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem outside_channels (K : Type) [Field K] (r : ℕ) (hr : 0 < r) :
    (fun n => table (pairFamily K n)) ∉ Channels K r := by
  rintro ⟨u,hu,all⟩
  obtain ⟨t,ht,gap⟩ := successor_gap (r^2) (Nat.pow_pos hr) (even_bounded hu)
  obtain ⟨A,B,ia,ib,P,c,e⟩ := all (2*t)
  have lo : (2*t+1)^(t+1) ≤ (table (pairFamily K (2*t))).rank := rank K t
  change table (pairFamily K (2*t)) = P.output at e
  rw [e] at lo
  apply gap.not_ge
  calc
    _ ≤ (2*t+1)^(t+1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := lo.trans (P.rank_le.trans (c.trans (Nat.mul_le_mul_left _ (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hr (by omega)))))

def FixedWidth (K : Type) [Field K] : Set (Polys K) :=
  {p | ∃ r, 0 < r ∧ p ∈ Width K r}

theorem lower (K : Type) [Field K] : pairFamily K ∉ FixedWidth K := by
  rintro ⟨r,hr,h⟩
  exact outside_channels K r hr (to_channels h)

theorem strict (K : Type) [Field K] : FixedWidth K ⊂ Formulas K := by
  refine ⟨?_,fun reverse => lower K (reverse (upper K))⟩
  rintro p ⟨r,_,h⟩
  exact in_formulas h

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Paired
