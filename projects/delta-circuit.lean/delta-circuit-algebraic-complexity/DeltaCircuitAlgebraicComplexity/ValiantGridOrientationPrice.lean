import DeltaCircuitAlgebraicComplexity.ValiantGridThinCuts

/-! If a two-term source loses too much rank on even one thin cut,
its partner covers every cut. For general sums a price violation forces
two distinct output tensors to survive all thin cuts. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k N : ℕ} {K : Type} [Field K] {y z w : Format (Arena d) K}
  {c p B : ℝ} {h : Arena d → ℝ} {t : ℝ}

theorem Targets.other_covers (a : Targets d K c y p) (b : TwoFrom y z w)
    (thin : Thin h t) (small : 2 * levelRank h t z < levelRank h t y) :
    ∀ g u, levelRank g u y ≤ 2 * levelRank g u w := by
  intro g u
  exact (a.two_disjoint (g := g) (u := u) b
    (fun i j r s f _ v _ => thin i j r s f v)).resolve_left small.not_ge

theorem two_term_length (hc : 0 < c)
    (b : TwoFrom (copies (fullBlock d K) N) z w)
    (s : Stock d K c w p) (le : p ≤ B)
    (thin : Thin h t)
    (small : 2 * levelRank h t z < levelRank h t (copies (fullBlock d K) N)) :
    2 * (d:ℝ) * N ≤ c * Real.log B + 2 * d := by
  have a := (full_targets d K c).copies N
  have cov : Covered d K c N B 2 :=
    ⟨w,p,s,le,fun x u => a.other_covers b thin small _ u⟩
  have q := cov.length hc (by decide)
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Nat.cast_ofNat,binaryScale] at q
  exact q.trans_eq (by field_simp)

theorem uncovered_list (b : UnderCap c (copies (fullBlock d K) N) B k)
    (miss : ¬Covered d K c N B k) :
    let y := copies (fullBlock d K) N
    letI := y.finite
    ∃ l : List (Tensor (Arena d) y.alphabet K), l.length = k ∧ l.sum = y.data ∧
      (∀ v ∈ l, Within c B v) ∧
      (∀ σ : Fin d → Bool, ∃ v ∈ l, Handles σ (rebox y v) y k) ∧
      ∃ v ∈ l, ∃ w ∈ l, v ≠ w ∧ PassesThin (rebox y v) y k ∧ PassesThin (rebox y w) y k := by
  let y := copies (fullBlock d K) N
  let := y.finite
  obtain ⟨l,len,sum,le,sel⟩ := ((full_targets d K c).copies N).orientation_list b
  exact ⟨l,len,sum,le,sel,two_thin_members l sel (fun v hv =>
    Within.no_cover (y := y) rfl (le v hv) miss)⟩

theorem two_term_obstruction (hc : 0 < c)
    (b : UnderCap c (copies (fullBlock d K) N) B 2)
    (cheap : c * Real.log B + 2 * d < 2 * (d:ℝ) * N) :
    let y := copies (fullBlock d K) N
    ∃ z w q r, Stock d K c z q ∧ q ≤ B ∧ Stock d K c w r ∧ r ≤ B ∧ TwoFrom y z w ∧
      (∃ h t, 2 * levelRank h t z < levelRank h t y) ∧
      (∃ g u, 2 * levelRank g u w < levelRank g u y) ∧
      ∀ h t g u, 2 * levelRank h t z < levelRank h t y →
        2 * levelRank g u w < levelRank g u y → Crossed h t g u := by
  have a := (full_targets d K c).copies N
  obtain ⟨z,w,q,r,s,sb,l,lb,two⟩ := a.two_sources b
  have miss : ¬Covered d K c N B 2 := by
    intro cov
    have h := cov.length hc (by decide)
    rw [Nat.cast_ofNat,binaryScale] at h
    have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact cheap.not_ge (h.trans_eq (by field_simp))
  obtain ⟨x,t,lt⟩ := uncovered_iff.mp miss z q s sb
  obtain ⟨x',t',lt'⟩ := uncovered_iff.mp miss w r l lb
  exact ⟨z,w,q,r,s,sb,l,lb,two,⟨_,t,lt⟩,⟨_,t',lt'⟩,fun _ _ _ _ => a.two_crossed two⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
