import DeltaCircuitAlgebraicComplexity.ValiantGridRadialReduction

/-! A rank profile records only cut capacities, not the existence of a
decoder. Products of profiles can be purchased by concatenating stocks. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions
variable {d : ℕ} {K : Type} [Field K] {c p q : ℝ}
  {x y : Format (Arena d) K}

theorem Stock.concat_profile (a : Stock d K c x p) (b : Stock d K c y q) :
    ∃ z, Stock d K c z (p*q) ∧ ∀ h t,
      levelRank h t z = levelRank h t x * levelRank h t y := by
  induction b with
  | empty =>
    rw [mul_one]
    refine ⟨x,a,fun h t => ?_⟩
    have one : levelRank h t (oneBox (Arena d) K) = 1 := Cut.unit_value _ K
    rw [one,mul_one]
  | @push u v s r _ hv ih =>
    obtain ⟨z,stock,eq⟩ := ih
    rw [mul_left_comm p r s]
    refine ⟨_,stock.push hv,fun h t => ?_⟩
    rw [levelRank_pair_eq,eq,levelRank_pair_eq,mul_assoc]

def crossing (h : Arena d → ℝ) (t : ℝ) (a b : Arena d) : ℕ :=
  if (h a < t ↔ h b < t) then 1 else 2

theorem crossing_path (h : Arena d → ℝ) (t : ℝ) (a b u v : Arena d) :
    crossing h t a b ≤ crossing h t u a * crossing h t u v * crossing h t v b := by
  by_cases ha : h a < t <;> by_cases hb : h b < t <;>
    by_cases hu : h u < t <;> by_cases hv : h v < t <;>
    norm_num [crossing,ha,hb,hu,hv]

theorem signal_pair_level (K : Type) [Field K] (g : Grid d) (a b : Site d)
    (h : Arena d → ℝ) (t : ℝ) :
    levelRank h t (signal K g (fun i => i = a ∨ i = b)) =
      crossing h t (place g (.inl a)) (place g (.inl b)) := by
  classical
  have mem : ∃ i : Site d, i = a ∨ i = b := ⟨a,Or.inl rfl⟩
  rw [signal_level K g mem]
  by_cases ha : h (place g (.inl a)) < t <;> by_cases hb : h (place g (.inl b)) < t <;>
    simp [splitsSites,or_and_right,exists_or,crossing,ha,hb]

theorem hub_level (K : Type) [Field K] (g : Grid d) (i j : Fin (d+1))
    (h : Arena d → ℝ) (t : ℝ) :
    crossing h t (place g (.inl (.inl i))) (place g (.inl (.inl j))) ≤
      levelRank h t (signal K g (members d (Loop.trunk d))) := by
  rw [← signal_pair_level K g (.inl i) (.inl j)]
  have m : Locally (signal K g (members d (Loop.trunk d)))
      (signal K g (fun a => a = .inl i ∨ a = .inl j)) := by
    apply signal_subset
    rintro a (rfl | rfl) <;> simp [members,trunk_slots] <;> omega
  let := (signal K g (members d (Loop.trunk d))).finite
  let := (signal K g (fun a => a = .inl i ∨ a = .inl j)).finite
  exact Cut.monotone (Equiv.sumCompl fun a => h a < t) m

theorem hub_constant_level (K : Type) [Field K] (g : Grid d)
    (h : Arena d → ℝ) (t v : ℝ) (fixed : ∀ i, h (place g (.inl (.inl i))) = v) :
    levelRank h t (signal K g (members d (Loop.trunk d))) = 1 := by
  classical
  have fits : ∀ k ∈ (Loop.trunk d).slots, k ≤ d := by simp [trunk_slots]
  rw [signal_level K g (member_exists _ fits),ite_eq_right]
  rintro ⟨⟨i | i,hi,l⟩,⟨j | j,hj,r⟩⟩
  · rw [fixed] at l r
    exact r l
  · exact False.elim hj
  · exact False.elim hi
  · exact False.elim hi

theorem route_stock (K : Type) [Field K] (c : ℝ) (g : Grid d)
    (free : width d (read g) (Loop.trunk d) = 0) (i j : Port d) :
    ∃ z, Stock d K c z (Real.exp ((lengthAt d (read g) (stepSize d) i +
      lengthAt d (read g) (stepSize d) j) / c)) ∧
      (∀ h t, crossing h t (.inr i) (.inr j) ≤ levelRank h t z) ∧
      ∀ h t v, (∀ a, h (place g (.inl (.inl a))) = v) →
        h (.inr i) = v → h (.inr j) = v → levelRank h t z = 1 := by
  have fits : ∀ k ∈ (Loop.trunk d).slots, k ≤ d := by simp [trunk_slots]
  have s := ((Stock.empty (c := c) (K := K) |>.push (.link g i)).push
    (.diagonal g (Loop.trunk d) fits)).push (.link g j)
  rw [free,mul_zero,zero_div,Real.exp_zero,mul_one,one_mul,← Real.exp_add,
    ← add_div,add_comm (lengthAt d (read g) (stepSize d) j)] at s
  have one (h : Arena d → ℝ) (t : ℝ) : levelRank h t (oneBox (Arena d) K) = 1 :=
    Cut.unit_value _ K
  refine ⟨_,s,?_,?_⟩
  · intro h t
    rw [levelRank_pair_eq,levelRank_pair_eq,levelRank_pair_eq,one,one_mul,
      signal_pair_level,signal_pair_level]
    exact (crossing_path h t _ _ _ _).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hub_level K g (endpoint i) (endpoint j) h t)))
  · intro h t v fixed l r
    rw [levelRank_pair_eq,levelRank_pair_eq,levelRank_pair_eq,one,one_mul,
      signal_pair_level,signal_pair_level,hub_constant_level K g h t v fixed]
    change crossing h t _ (.inr i) * 1 * crossing h t _ (.inr j) = 1
    simp [crossing,fixed,l,r]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
