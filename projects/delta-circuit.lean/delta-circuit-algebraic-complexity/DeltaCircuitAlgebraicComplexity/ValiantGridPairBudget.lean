import DeltaCircuitAlgebraicComplexity.ValiantGridWeightedRoutes

/-! Four fixed supply profiles on two axes: omit one out of three copies
of either wire, or cross two copies and keep the third straight. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K] {c : ℝ}

theorem wire_stock (K : Type) [Field K] (c : ℝ) (e : Fin d) (n : ℕ) :
    ∃ z, Stock d K c z (Real.exp (2/c)^n) ∧ ∀ h t,
      levelRank h t z = levelRank h t (demand K e)^n := by
  obtain ⟨z,s,r⟩ := direct_block_stock K c [e]
  rw [List.length_singleton,pow_one] at s
  obtain ⟨x,v,q⟩ := s.profile_power n
  refine ⟨x,v,fun h t => ?_⟩
  have one : levelRank h t (oneBox (Arena d) K) = 1 := Cut.unit_value _ K
  rw [q,r,block,block,levelRank_pair_eq,one,mul_one]

theorem light_pair (K : Type) [Field K] (hc : 0 < c) (i j : Fin d) :
    ∃ z p, Stock d K c z p ∧ p < (Real.exp (2/c)^2)^3 ∧ ∀ h t,
      levelRank h t z = levelRank h t (demand K i)^2 * levelRank h t (demand K j)^3 := by
  obtain ⟨x,a,r⟩ := wire_stock K c i 2
  obtain ⟨y,b,s⟩ := wire_stock K c j 3
  obtain ⟨z,v,eq⟩ := a.concat_profile b
  refine ⟨z,_,v,?_,fun h t => by rw [eq,r,s]⟩
  rw [← pow_add,← pow_mul]
  exact pow_lt_pow_right₀ (Real.one_lt_exp_iff.mpr (by positivity)) (by decide)

theorem heavy_pair (K : Type) [Field K] (hc : 0 < c) (hd : 3 ≤ d)
    (i j : Fin d) (ne : i ≠ j) (b : Bool) :
    ∃ z p, Stock d K c z p ∧ p < (Real.exp (2/c)^2)^3 ∧
      levelRank (routeCut i j b) 1 z ≤ 2^2 ∧
      ∀ σ, routeSide i j σ = b → ∀ m u v : ℕ, 2*m ≤ u → u ≤ 3*m → 2*m ≤ v → v ≤ 3*m →
        ∀ h t, 2^u * 2^v ≤ (wireLabels i (σ i) h t ^ u * wireLabels j (σ j) h t ^ v) *
          levelRank h t z ^ m := by
  obtain ⟨x,p,buy,lt,one,cap⟩ := cheap_cross_routes K hc hd i j ne b
  obtain ⟨y,ys,yr⟩ := buy.profile_power 2
  obtain ⟨u,us,ur⟩ := wire_stock K c i 1
  obtain ⟨v,vs,vr⟩ := wire_stock K c j 1
  obtain ⟨a,as',ar⟩ := us.concat_profile vs
  obtain ⟨z,zs,zr⟩ := ys.concat_profile as'
  refine ⟨z,_,zs,?_,?_,?_⟩
  · rw [pow_one,← sq,pow_succ _ 2]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ lt buy.pos.le (by decide)) (by positivity)
  · rw [zr,yr,ar,ur,vr,one,one_pow,one_mul,pow_one,pow_one,
      demand_crossing K _ _ i b,demand_crossing K _ _ j true]
    unfold crossing
    split_ifs <;> decide
  · intro σ eq m a' b' la ha lb hb h t
    have cross := labels_cross buy i j σ (fun τ q => cap τ (q.trans eq)) h t
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le la
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le lb
    have left := labels_direct K i (σ i) h t (show r ≤ m by omega)
    have right := labels_direct K j (σ j) h t (show s ≤ m by omega)
    have bound := Nat.mul_le_mul (Nat.pow_le_pow_left cross (2*m)) (Nat.mul_le_mul left right)
    rw [zr,yr,ar,ur,vr,pow_one,pow_one]
    simp only [mul_pow,pow_add,← pow_mul] at bound ⊢
    convert bound using 1 <;> ring

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
