import DeltaCircuitAlgebraicComplexity.ValiantGridFourProfiles

/-! Fill the other axes directly. The extension multiplies both budget
and observed dimensions, but contributes rank one on all four bad cuts. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K] {c : ℝ}

theorem full_rank_product (K : Type) [Field K] (h : Arena d → ℝ) (t : ℝ) :
    levelRank h t (fullBlock d K) = ∏ e, levelRank h t (demand K e) := by
  have aux (l : List (Fin d)) (nd : l.Nodup) :
      levelRank h t (block K l) = ∏ e ∈ l.toFinset, levelRank h t (demand K e) := by
    induction l with
    | nil =>
      rw [block,List.toFinset_nil,Finset.prod_empty]
      exact Cut.unit_value _ K
    | cons i l ih =>
      obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
      rw [block,levelRank_pair_eq,ih tail,List.toFinset_cons,Finset.prod_insert (by simpa)]
  have eq : (List.finRange d).toFinset = Finset.univ := by ext; simp
  simpa only [eq,fullBlock] using aux (List.finRange d) (List.nodup_finRange d)

theorem complete_weights (K : Type) [Field K] (i j : Fin d) (ne : i ≠ j)
    (l : List (Fin d)) (h : Arena d → ℝ) (t : ℝ)
    (eq : levelRank h t (fullBlock d K) =
      levelRank h t (demand K i) * levelRank h t (demand K j) * levelRank h t (block K l))
    (σ : Fin d → Bool) (w : Fin d → ℕ) {N R : ℕ} (le : ∀ e, w e ≤ N)
    (pair : 2^w i * 2^w j ≤ (wireLabels i (σ i) h t ^ w i * wireLabels j (σ j) h t ^ w j) * R) :
    2^(∑ e, w e) ≤ (∏ e, wireLabels e (σ e) h t ^ w e) * (R * levelRank h t (block K l)^N) := by
  let s := ((Finset.univ : Finset (Fin d)).erase i).erase j
  have out (f : Fin d → ℕ) : (∏ e, f e) = f i * f j * ∏ e ∈ s, f e := by
    have mem : j ∈ (Finset.univ : Finset (Fin d)).erase i := by simp [ne.symm]
    rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i),← Finset.mul_prod_erase _ f mem,mul_assoc]
  have pos (e : Fin d) := (Supply.target (c := 1) (K := K) e).binary.pos h t
  rw [full_rank_product,out] at eq
  have tail := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pos i) (pos j)) eq
  have rest := Finset.prod_le_prod (s := s) (fun e _ => labels_direct K e (σ e) h t (le e))
  rw [Finset.prod_mul_distrib,Finset.prod_pow,tail] at rest
  have dim : 2^(∑ e, w e) = ∏ e, (2:ℕ)^w e := by rw [Finset.prod_pow_eq_pow_sum]
  rw [dim,out,out (fun e => wireLabels e (σ e) h t ^ w e),mul_mul_mul_comm
    (wireLabels i (σ i) h t ^ w i * wireLabels j (σ j) h t ^ w j)]
  exact Nat.mul_le_mul pair rest

theorem four_rest (K : Type) [Field K] (i j : Fin d) (l : List (Fin d))
    (hi : i ∉ l) (hj : j ∉ l) (a : Bool ⊕ Bool) :
    levelRank (fourCuts i j a) 1 (block K l) = 1 := by
  rcases a with b | (_ | _)
  · exact remaining_rank_one K i j b l hi hj
  · exact isolate_block K i l hi
  · exact isolate_block K j l hj

def WeightedCover {I : Type} (z : I → Format (Arena d) K) (N : ℕ) : Prop :=
  ∀ (σ : Fin d → Bool) (w : Fin d → ℕ), (∀ e, w e ≤ N) → ∃ a, ∀ h t,
    2^(∑ e, w e) ≤ (∏ e, wireLabels e (σ e) h t ^ w e) * levelRank h t (z a)

theorem four_weighted (K : Type) [Field K] (hc : 0 < c) (hd : 3 ≤ d)
    (i j : Fin d) (ne : i ≠ j) :
    ∃ r : ℝ, 0 < r ∧ r < (Real.exp (2/c)^d)^3 ∧ ∀ m : ℕ,
      ∃ z : Bool ⊕ Bool → Format (Arena d) K,
        (∀ a, ∃ p, Stock d K c (z a) p ∧ p ≤ r^m) ∧ WeightedCover z (3*m) ∧
        ∀ a, levelRank (fourCuts i j a) 1 (z a) ≤ 2^(2*m) := by
  obtain ⟨l,len,hi,hj,eq⟩ := remaining_axes K i j ne
  obtain ⟨y,buy,rank⟩ := direct_block_stock K c l
  obtain ⟨v,bv,rv⟩ := buy.profile_power 3
  obtain ⟨x,cheap,small,cap⟩ := four_profiles K hc hd i j ne
  choose p bx bound using cheap
  choose u bu ru using fun a => (bx a).concat_profile bv
  obtain ⟨a,_,high⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  refine ⟨_,(bu a).pos,?_,?_⟩
  · have L := mul_lt_mul_of_pos_right (bound a) bv.pos
    rw [← mul_pow,← pow_add,← len] at L
    exact L
  intro m
  choose z bz rz using fun b => (bu b).profile_power m
  refine ⟨z,fun b => ⟨_,bz b,pow_le_pow_left₀ (bu b).pos.le
    (mul_le_mul_of_nonneg_right (high b (Finset.mem_univ b)) bv.pos.le) m⟩,?_,?_⟩
  · intro σ w le
    obtain ⟨b,pair⟩ := cap σ m (w i) (w j) (le i) (le j)
    refine ⟨b,fun h t => ?_⟩
    rw [rz,ru,rv,rank,mul_pow,← pow_mul]
    exact complete_weights K i j ne l h t (eq h t) σ w le (pair h t)
  · intro b
    rw [rz,ru,rv,rank,four_rest K i j l hi hj,one_pow,mul_one,pow_mul]
    exact Nat.pow_le_pow_left (small b) m

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
