import DeltaCircuitAlgebraicComplexity.ValiantGridExchange

/-! The source rank is a product of unary factors in the exchange
switches. This statement is about stocks, not about their decoded images. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal
variable {d : ℕ} {K : Type} [Field K] {c p : ℝ} {z : Format (Arena d) K}

theorem Supply.exchange_union (a : Supply d K c z p) (h : Arena d → ℝ) (t : ℝ)
    (s r : Finset (Fin d)) (dis : Disjoint s r) :
    levelRank (exchange h (s ∪ r)) t z * levelRank h t z =
      levelRank (exchange h s) t z * levelRank (exchange h r) t z := by
  cases a with
  | target e => simp only [demand_exchange]
  | diagonal g q fits =>
    have same (u : Finset (Fin d)) :
        levelRank (exchange h u) t (signal K g (members d q)) =
          levelRank h t (signal K g (members d q)) := by
      apply signal_level_congr K g (member_exists q fits)
      rintro (i | i) hi
      · rfl
      · exact False.elim hi
    rw [same,same,same]
  | link g i =>
    let S := fun j : Site d => j = .inl (endpoint i) ∨ j = .inr i
    have eq (u v : Finset (Fin d)) (agree : i.1 ∈ u ↔ i.1 ∈ v) :
        levelRank (exchange h u) t (signal K g S) =
          levelRank (exchange h v) t (signal K g S) := by
      apply signal_level_congr K g ⟨_,Or.inr rfl⟩
      rintro j (rfl | rfl)
      · rfl
      · simp [place,exchange,agree]
    change levelRank _ _ (signal K g S) * _ = _ * _
    by_cases hi : i.1 ∈ s
    · have ne := Finset.disjoint_left.mp dis hi
      rw [eq (s ∪ r) s (by simp [hi]),eq r ∅ (by simp [ne]),exchange_empty]
    · rw [eq (s ∪ r) r (by simp [hi]),eq s ∅ (by simp [hi]),exchange_empty,mul_comm]

theorem Stock.exchange_union (a : Stock d K c z p) (h : Arena d → ℝ) (t : ℝ)
    (s r : Finset (Fin d)) (dis : Disjoint s r) :
    levelRank (exchange h (s ∪ r)) t z * levelRank h t z =
      levelRank (exchange h s) t z * levelRank (exchange h r) t z := by
  induction a with
  | empty =>
    have unit (u : Arena d → ℝ) : levelRank u t (oneBox (Arena d) K) = 1 :=
      Cut.unit_value _ K
    simp only [unit]
  | push _ b ih =>
    simp only [levelRank_pair_eq]
    rw [mul_mul_mul_comm,ih,b.exchange_union h t s r dis,mul_mul_mul_comm]

def switchFactor (z : Format (Arena d) K) (h : Arena d → ℝ) (t : ℝ) (e : Fin d) : ℝ :=
  (levelRank (exchange h {e}) t z : ℝ) / levelRank h t z

theorem Stock.exchange_product (a : Stock d K c z p) (h : Arena d → ℝ) (t : ℝ)
    (s : Finset (Fin d)) :
    (levelRank (exchange h s) t z : ℝ) = levelRank h t z * ∏ e ∈ s, switchFactor z h t e := by
  have pos : (0:ℝ) < levelRank h t z := by exact_mod_cast a.binary.pos h t
  induction s using Finset.induction_on with
  | empty => simp [exchange_empty]
  | @insert i s hi ih =>
    have eq := a.exchange_union h t {i} s (by simpa)
    rw [Finset.singleton_union] at eq
    have real := congrArg (Nat.cast : ℕ → ℝ) eq
    simp only [Nat.cast_mul] at real
    rw [Finset.prod_insert hi,mul_left_comm,← ih,switchFactor,div_mul_eq_mul_div,
      eq_div_iff pos.ne']
    exact real

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
