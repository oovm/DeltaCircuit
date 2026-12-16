import DeltaCircuitAlgebraicComplexity.ValiantWireNativeColumns

/-! A single tie break for the whole decomposition. Concentrate equal-cut
terms by maximizing the sum of squared multiplicities. The resulting
linear costs can favor any chosen cut in a tie without changing the sum. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

variable {J : Type} [Fintype J] {b : ℕ}

def concentration (a : I → Ends E Bool) := ∑ d, (multiplicity a d)^2

def loadCost (a : I → Ends E Bool) (d c : Ends E Bool) :=
  2 * (Fintype.card I - multiplicity a c) + offCut d c

structure Concentrated (m : ℕ) (o : Input E w) (a : I → Ends E Bool)
    (u v : I → Table E K w) : Prop extends Least m o a u v where
  peak : ∀ (J : Type) [Fintype J] (c : J → Ends E Bool) (U V : J → Table E K w),
    Least m o c U V → Fintype.card J ≤ Fintype.card I → concentration c ≤ concentration a

theorem choose_concentrated (h : WireSum K E m w b) (o : Input E w) :
    ∃ (J : Type) (_ : Fintype J) (c : J → Ends E Bool) (U V : J → Table E K w),
      Fintype.card J ≤ b ∧ Concentrated m o c U V := by
  let possible (n : ℕ) := ∃ (J : Type) (_ : Fintype J) (c : J → Ends E Bool)
    (U V : J → Table E K w), Fintype.card J ≤ b ∧ Least m o c U V ∧ concentration c = n
  let B := ∑ _d : Ends E Bool, b^2
  have bound (n) (hn : possible n) : n ≤ B := by
    obtain ⟨J,fJ,c,U,V,le,_,rfl⟩ := hn
    apply sum_le_sum
    intro d _
    exact Nat.pow_le_pow_left ((card_le_univ _).trans le) _
  let A := (range (B+1)).filter possible
  have mem (n) (hn : possible n) : n ∈ A :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound n hn)),hn⟩
  have ne : A.Nonempty := by
    obtain ⟨J,fJ,c,U,V,le,opt⟩ := choose_minimum h o
    exact ⟨_,mem _ ⟨J,fJ,c,U,V,le,opt,rfl⟩⟩
  obtain ⟨n,hn,best⟩ := exists_max_image A id ne
  obtain ⟨J,fJ,c,U,V,le,opt,rfl⟩ := (mem_filter.mp hn).2
  exact ⟨J,fJ,c,U,V,le,opt,fun T ft d X Y ht small =>
    best _ (mem _ ⟨T,ft,d,X,Y,small.trans le,ht,rfl⟩)⟩

private theorem tangent (N x y t : ℕ) (le : x ≤ N) (bit : t ≤ 1) :
    let c := 2 * (N-x) + t
    x*c + x^2 + 2*N*y ≤ y*c + y^2 + 2*N*x := by
  dsimp only
  have e := Nat.sub_add_cancel le
  have gap : 2*x*y + x*t ≤ x^2 + y^2 + y*t := by
    rcases le_or_gt x y with h|h
    · nlinarith [Nat.mul_le_mul_right t h, sq_nonneg ((x : ℤ) - y)]
    · have q : 0 ≤ (x : ℤ) - y - t := by omega
      have r : 0 ≤ (x : ℤ) - y := by omega
      nlinarith [mul_nonneg r q]
  nlinarith [congrArg (fun z => x*z) e, congrArg (fun z => y*z) e]

private theorem group_cost (a : I → Ends E Bool) (f : Ends E Bool → ℕ) :
    (∑ c, multiplicity a c * f c) = ∑ i, f (a i) := by
  rw [← sum_fiberwise univ a (fun i => f (a i))]
  apply sum_congr rfl
  intro c _
  unfold multiplicity
  rw [← smul_eq_mul,← sum_const]
  apply sum_congr (by ext i; simp)
  intro i hi
  exact congrArg f (mem_filter.mp hi).2.symm

theorem Concentrated.prefer (h : Concentrated m o a u v) (d : Ends E Bool) :
    Preferred (loadCost a d) m o a u v := by
  refine ⟨h.toLeast,?_⟩
  intro J fJ c U V wide total count
  have opt : Least m o c U V :=
    ⟨wide,total,fun n sum => count.trans (h.minimal _ sum)⟩
  have len := h.minimal _ ((products_iff o).mp
    (show Products K E m w (Fintype.card J) o from ⟨J,fJ,c,U,V,le_rfl,wide,total⟩))
  have peak := h.peak J c U V opt count
  have step (e : Ends E Bool) :
      multiplicity a e * loadCost a d e + (multiplicity a e)^2 +
        multiplicity c e * (2*Fintype.card I) ≤
      multiplicity c e * loadCost a d e + (multiplicity c e)^2 +
        multiplicity a e * (2*Fintype.card I) := by
    rw [Nat.mul_comm (multiplicity c e) (2*_), Nat.mul_comm (multiplicity a e) (2*_)]
    exact tangent _ _ _ _ (card_le_univ _) (by unfold offCut; split <;> decide)
  have s := sum_le_sum (s := univ) fun e _ => step e
  simp only [sum_add_distrib,group_cost,sum_const,card_univ,smul_eq_mul,
    le_antisymm count len] at s
  unfold concentration at peak
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
