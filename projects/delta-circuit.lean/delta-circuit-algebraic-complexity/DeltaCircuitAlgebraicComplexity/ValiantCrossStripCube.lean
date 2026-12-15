import DeltaCircuitAlgebraicComplexity.ValiantCrossPairedWords

/-! Two saturated strips force an exponential dimension even when all their blocks are singular. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S]

/-- Partition into a smallest covering batch and all the other tests.
The former costs at most twice the vector dimension in subset count. -/
theorem Tests.cubic [Fintype I] [Nonempty Q] (T : Tests K I Q) :
    2 ^ Fintype.card I ≤ 2 * Fintype.card Q ^ 3 := by
  classical
  let q := Fintype.card Q
  have pos : 0 < q := Fintype.card_pos
  by_cases small : 2 ^ Fintype.card I ≤ q
  · have aux : q ≤ q ^ 3 := Nat.le_self_pow (by decide) q
    exact small.trans (aux.trans (by change q^3 ≤ 2*q^3; omega))
  let good := (Finset.univ : Finset I).powerset.filter (fun c => q < 2 ^ c.card)
  have member (c : Finset I) : c ∈ good ↔ q < 2 ^ c.card := by
    simp [good]
  obtain ⟨c,hc,least⟩ := good.exists_min_image Finset.card
    ⟨Finset.univ,(member _).mpr (by simpa using lt_of_not_ge small)⟩
  have large := (member c).mp hc
  have cp : 0 < c.card := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,pow_zero] at large
    omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp cp
  have half : 2 ^ (c.card-1) ≤ q := by
    by_contra! bigger
    have e := least (c.erase i) ((member _).mpr (by rwa [Finset.card_erase_of_mem hi]))
    rw [Finset.card_erase_of_mem hi] at e
    omega
  have bound : 2 ^ c.card ≤ 2*q := by
    calc
      2 ^ c.card = 2 * 2 ^ (c.card-1) := by
        rw [← pow_succ',Nat.sub_add_cancel cp]
      _ ≤ _ := Nat.mul_le_mul_left _ half
  have out := T.count_outside (Finset.univ \ c) c Finset.sdiff_disjoint large
  rw [Finset.card_univ_sdiff] at out
  calc
    2 ^ Fintype.card I = 2 ^ (Fintype.card I - c.card) * 2 ^ c.card := by
      rw [← pow_add,Nat.sub_add_cancel (Finset.card_le_univ c)]
    _ ≤ q^2 * (2*q) := Nat.mul_le_mul out bound
    _ = 2 * Fintype.card Q ^ 3 := by unfold q; ring

omit [DecidableEq Q] in
theorem right_section [DecidableEq R] (D : Matrix R Q K)
    (full : Fintype.card R ≤ D.rank) : ∃ V : Matrix Q R K, D * V = 1 := by
  classical
  have sur : Function.Surjective D.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (le_antisymm (rank_le_card_height _) full)
  obtain ⟨v,hv⟩ := (Matrix.toLin' D).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr sur)
  refine ⟨LinearMap.toMatrix' v,?_⟩
  have h := congrArg LinearMap.toMatrix' hv
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] at h
  exact h

/-- Normalize the two full strips at one address. Every other address
is retained, including ones whose individual blocks are all singular. -/
theorem Scheme.to_tests (X : Scheme K I Q R S) (a : I)
    (left : Fintype.card R ≤ (X.A a).rank) (right : Fintype.card S ≤ (X.D a).rank) :
    Nonempty (Tests K {i : I // i ≠ a} Q) := by
  classical
  obtain ⟨U,hU⟩ := right_section (X.A a)ᵀ (by rwa [rank_transpose])
  obtain ⟨V,hV⟩ := right_section (X.D a) right
  have rev : Uᵀ * X.A a = 1 := by
    simpa only [transpose_mul,transpose_transpose,transpose_one] using congrArg Matrix.transpose hU
  let L (i : I) := X.A i * Uᵀ
  let R' (i : I) := V * X.D i
  let Y (i : I) := X.A a * X.B i
  have e (i j : I) (hj : j ≠ a) : L i * Y j - Y j * R' i =
      X.A i * X.B j + X.C j * X.D i := by
    have f : Y j = -(X.C j * X.D a) := eq_neg_of_add_eq_zero_left (X.off a j hj.symm)
    have l : L i * Y j = X.A i * X.B j := by
      unfold L Y
      rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,rev,Matrix.one_mul]
    rw [l,f]
    unfold R'
    rw [Matrix.neg_mul,Matrix.mul_assoc (X.C j),← Matrix.mul_assoc (X.D a),hV,
      Matrix.one_mul,sub_neg_eq_add]
  exact ⟨⟨fun i => L i.val,fun i => R' i.val,fun i => Y i.val,
    fun i => (e i.val i.val i.property).trans (X.diag _),
    fun i j ne => sub_eq_zero.mp ((e i.val j.val j.property).trans
      (X.off _ _ (fun h => ne (Subtype.ext h))))⟩⟩

theorem Scheme.full_strips [Fintype I] [Nonempty Q] (X : Scheme K I Q R S) (a : I)
    (left : Fintype.card R ≤ (X.A a).rank) (right : Fintype.card S ≤ (X.D a).rank) :
    2 ^ (Fintype.card I - 1) ≤ 2 * Fintype.card Q ^ 3 := by
  classical
  obtain ⟨T⟩ := X.to_tests a left right
  have low := T.cubic
  have h : Fintype.card {i : I // i ≠ a} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (fun i : I => i = a),Fintype.card_subtype_eq]
  rwa [h] at low

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
