import DeltaCircuitAlgebraicComplexity.ValiantGridRouteRank

/-! Crossing two wires preserves the lower bound on every cut aligned
with their respective row ends. One of the two replacement paths is shorter. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions
variable {d : ℕ} {K : Type} [Field K] {c : ℝ}

theorem crossing_matching (h : Arena d → ℝ) (t : ℝ) (a b u v : Arena d)
    (ab : h b < t → h a < t) (uv : h v < t → h u < t) :
    crossing h t a b * crossing h t u v ≤ crossing h t a v * crossing h t b u := by
  by_cases ha : h a < t <;> by_cases hb : h b < t <;>
    by_cases hu : h u < t <;> by_cases hv : h v < t <;>
    simp_all only [crossing] <;> norm_num at *

theorem demand_crossing (K : Type) [Field K] (h : Arena d → ℝ) (t : ℝ) (i : Fin d)
    (b : Bool) : levelRank h t (demand K i) = crossing h t (tipAt i b) (tipAt i (!b)) := by
  unfold demand
  rw [signal_pair_level]
  cases b <;> simp [tipAt,place,crossing,iff_comm]

def routeSide (i j : Fin d) (σ : Fin d → Bool) : Bool :=
  if σ j then !(σ i) else σ i

theorem route_match (K : Type) [Field K] (i j : Fin d) (σ : Fin d → Bool)
    {h : Arena d → ℝ} {t : ℝ} (al : Aligned σ h t) :
    let b := routeSide i j σ
    levelRank h t (demand K i) * levelRank h t (demand K j) ≤
      crossing h t (tipAt i b) (tipAt j true) * crossing h t (tipAt i (!b)) (tipAt j false) := by
  have m := crossing_matching h t _ _ _ _ (al i) (al j)
  rw [demand_crossing K h t i (σ i),demand_crossing K h t j (σ j)]
  cases eq : σ j
  · simpa only [routeSide,eq,Bool.not_false,Bool.false_eq_true,↓reduceIte] using m
  · simpa only [routeSide,eq,Bool.not_true,Bool.not_not,↓reduceIte,mul_comm] using m

def routeCut (i j : Fin d) (b : Bool) : Arena d → ℝ
  | .inl a => if (a.2 j).val = 0 then 1 else 0
  | .inr p => if p = (i,b) ∨ p = (j,true) then 0 else 1

theorem routeCut_face (i j : Fin d) (ne : i ≠ j) (b : Bool) :
    Faces (routeCut i j b) 1 j true := by
  simp [Faces,tipAt,routeCut,ne.symm]

theorem cheap_cross_routes (K : Type) [Field K] (hc : 0 < c) (hd : 3 ≤ d)
    (i j : Fin d) (ne : i ≠ j) (b : Bool) :
    ∃ z p, Stock d K c z p ∧ p < Real.exp (2/c)^2 ∧ levelRank (routeCut i j b) 1 z = 1 ∧
      ∀ σ, routeSide i j σ = b → ∀ h t, Aligned σ h t →
        levelRank h t (demand K i) * levelRank h t (demand K j) ≤ levelRank h t z := by
  have free := shift_width hd j (Loop.trunk d) (by simp [trunk_slots])
  obtain ⟨x,s,rx,sx⟩ := route_stock K c (shift hd j) free (i,b) (j,true)
  obtain ⟨y,v,ry,sy⟩ := route_stock K c (0 : Grid d) (by rw [origin_read,width_origin])
    (i,!b) (j,false)
  rw [origin_read,length_origin,length_origin,one_add_one_eq_two] at v
  obtain ⟨z,q,r⟩ := s.concat_profile v
  refine ⟨z,_,q,?_,?_,?_⟩
  · rw [sq]
    exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr
      (div_lt_div_of_pos_right (shift_short hd i j ne b) hc)) (Real.exp_pos _)
  · rw [r,sx _ _ 0 (by intro a; simp [place,routeCut,shift])
      (by simp [routeCut]) (by simp [routeCut]),
      sy _ _ 1 (by intro a; simp [place,routeCut])
        (by cases b <;> simp [routeCut,ne]) (by simp [routeCut,ne.symm]),one_mul]
  · intro σ side h t al
    have le := route_match K i j σ al
    dsimp only at le
    rw [side] at le
    rw [r]
    exact le.trans (Nat.mul_le_mul (rx h t) (ry h t))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
