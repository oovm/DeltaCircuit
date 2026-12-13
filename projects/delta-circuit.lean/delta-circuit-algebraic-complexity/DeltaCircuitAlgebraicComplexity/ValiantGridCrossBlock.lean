import DeltaCircuitAlgebraicComplexity.ValiantGridCrossRoutes

/-! Complete each crossed pair with all remaining demands at full
price. The two stocks are fixed before the orientation is chosen. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K] {c : ℝ}

theorem block_append_level (K : Type) [Field K] (l r : List (Fin d))
    (h : Arena d → ℝ) (t : ℝ) :
    levelRank h t (block K (l ++ r)) = levelRank h t (block K l) * levelRank h t (block K r) := by
  induction l with
  | nil =>
    have one : levelRank h t (oneBox (Arena d) K) = 1 := Cut.unit_value _ K
    rw [List.nil_append,block,one,one_mul]
  | cons i l ih =>
    simp only [List.cons_append,block,levelRank_pair_eq,ih,mul_assoc]

theorem block_take_out (K : Type) [Field K] (l r : List (Fin d)) (i : Fin d)
    (h : Arena d → ℝ) (t : ℝ) :
    levelRank h t (block K (l ++ i :: r)) =
      levelRank h t (demand K i) * levelRank h t (block K (l ++ r)) := by
  rw [block_append_level,block_append_level,block,levelRank_pair_eq,mul_left_comm]

theorem remaining_axes (K : Type) [Field K] (i j : Fin d) (ne : i ≠ j) :
    ∃ l : List (Fin d), d = 2 + l.length ∧ i ∉ l ∧ j ∉ l ∧ ∀ h t, levelRank h t (fullBlock d K) =
      levelRank h t (demand K i) * levelRank h t (demand K j) * levelRank h t (block K l) := by
  obtain ⟨a,b,ei⟩ := List.mem_iff_append.mp (List.mem_finRange i)
  have mem : j ∈ a ++ b := by
    have m := List.mem_finRange j
    rw [ei] at m
    simpa [ne.symm] using m
  obtain ⟨r,s,ej⟩ := List.mem_iff_append.mp mem
  have nd := List.nodup_finRange d
  rw [ei] at nd
  have nd' : (i :: (a ++ b)).Nodup := (List.perm_middle (a := i) (l₁ := a) (l₂ := b)).nodup_iff.mp nd
  rw [ej] at nd'
  have nd'' : (i :: j :: (r ++ s)).Nodup :=
    (List.Perm.cons i (List.perm_middle (a := j) (l₁ := r) (l₂ := s))).nodup_iff.mp nd'
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd''
  refine ⟨r ++ s,?_,nd''.1.2,nd''.2.1,fun h t => ?_⟩
  · have x := congrArg List.length ei
    have y := congrArg List.length ej
    simp only [List.length_finRange,List.length_append,List.length_cons] at x y ⊢
    omega
  · rw [fullBlock,ei,block_take_out,ej,block_take_out,mul_assoc]

theorem direct_block_stock (K : Type) [Field K] (c : ℝ) (l : List (Fin d)) :
    ∃ z, Stock d K c z (Real.exp (2/c)^l.length) ∧
      ∀ h t, levelRank h t z = levelRank h t (block K l) := by
  induction l with
  | nil => rw [List.length_nil,pow_zero,block]; exact ⟨_,.empty,fun _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨z,a,eq⟩ := ih
    rw [List.length_cons,pow_succ']
    refine ⟨_,a.push (.target i),fun h t => ?_⟩
    rw [block,levelRank_pair_eq,levelRank_pair_eq,eq,mul_comm]

theorem remaining_rank_one (K : Type) [Field K] (i j : Fin d) (b : Bool)
    (l : List (Fin d)) (hi : i ∉ l) (hj : j ∉ l) :
    levelRank (routeCut i j b) 1 (block K l) = 1 := by
  induction l with
  | nil => exact Cut.unit_value _ K
  | cons e l ih =>
    simp only [List.mem_cons,not_or] at hi hj
    rw [block,levelRank_pair_eq,ih hi.2 hj.2,mul_one,demand_crossing K _ _ _ false]
    simp [crossing,tipAt,routeCut,Ne.symm hi.1,Ne.symm hj.1]

theorem cheap_cross_block (K : Type) [Field K] (hc : 0 < c) (hd : 3 ≤ d)
    (i j : Fin d) (ne : i ≠ j) (b : Bool) :
    ∃ z p, Stock d K c z p ∧ p < Real.exp (2/c)^d ∧ levelRank (routeCut i j b) 1 z = 1 ∧
      ∀ σ, routeSide i j σ = b → Handles σ z (fullBlock d K) 1 := by
  obtain ⟨l,len,hi,hj,eq⟩ := remaining_axes K i j ne
  obtain ⟨x,p,a,lt,one,le⟩ := cheap_cross_routes K hc hd i j ne b
  obtain ⟨y,s,sy⟩ := direct_block_stock K c l
  obtain ⟨z,v,prod⟩ := a.concat_profile s
  refine ⟨z,_,v,?_,?_,?_⟩
  · exact (mul_lt_mul_of_pos_right lt (by positivity : 0 < Real.exp (2/c)^l.length)).trans_eq
      ((pow_add _ _ _).symm.trans (congrArg (fun n : ℕ => Real.exp (2/c)^n) len.symm))
  · rw [prod,sy,one,remaining_rank_one K i j b l hi hj,one_mul]
  · intro σ side h t al
    rw [one_mul,prod,sy,eq]
    exact Nat.mul_le_mul_right _ (le σ side h t al)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
