import DeltaCircuitAlgebraicComplexity.ValiantGridCutRank

/-! A near-half subset whose size is not a multiple of the side length
must cut at least one more edge than a straight cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
open Finset

variable {n : ℕ}

def inside (s : Finset (Vertex n)) : Cut n := fun v => decide (v ∈ s)

def mixed (s : Finset (Vertex n)) (axis : Bool) : Finset (Fin (n+1)) :=
  univ.filter fun j => ∃ i : Fin n, cross (inside s) (axis,i,j)

theorem mixed_edge (s : Finset (Vertex n)) (axis : Bool) (j : ↥(mixed s axis)) :
    ∃ i : Fin n, cross (inside s) (axis,i,j.val) :=
  (mem_filter.mp j.property).2

theorem mixed_le (s : Finset (Vertex n)) :
    (mixed s true).card + (mixed s false).card ≤ Fintype.card (Boundary (inside s)) := by
  let pick (axis : Bool) (j : ↥(mixed s axis)) : Boundary (inside s) :=
    ⟨(axis,(mixed_edge s axis j).choose,j.val),(mixed_edge s axis j).choose_spec⟩
  let f : ↥(mixed s true) ⊕ ↥(mixed s false) → Boundary (inside s) :=
    Sum.elim (pick true) (pick false)
  have inj : Function.Injective f := by
    intro a b h
    have eq := congrArg (fun t => (t.val.1,t.val.2.2)) h
    cases a <;> cases b <;> simp [f,pick] at eq ⊢ <;> exact eq
  simpa using Fintype.card_le_of_injective f inj

theorem constant_line (s : Finset (Vertex n)) (axis : Bool) (j : Fin (n+1))
    (h : j ∉ mixed s axis) (a b : Fin (n+1)) :
    point axis a j ∈ s ↔ point axis b j ∈ s := by
  have go (u : Fin (n+1)) : point axis 0 j ∈ s ↔ point axis u j ∈ s := by
    induction u using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have step : ¬ cross (inside s) (axis,i,j) :=
        fun he => h (mem_filter.mpr ⟨mem_univ _,i,he⟩)
      simp [cross,source,target,inside] at step
      apply ih.trans
      exact ⟨fun ha => of_decide_eq_true (step.symm.trans (decide_eq_true ha)),
        fun hb => of_decide_eq_true (step.trans (decide_eq_true hb))⟩
  exact (go a).symm.trans (go b)

/-- If a whole direction contributes nothing, the side divides the area. -/
theorem directions (s : Finset (Vertex n)) (nd : ¬ (n+1) ∣ s.card) (axis : Bool) :
    0 < (mixed s axis).card := by
  by_contra! h
  have mono (j a b : Fin (n+1)) := constant_line s axis j
    (by simp [show mixed s axis = ∅ from card_eq_zero.mp (by omega)]) a b
  apply nd
  cases axis
  · have eq : s = univ ×ˢ (univ.filter fun j => (0,j) ∈ s) := by
      ext ⟨i,j⟩
      simpa [point] using mono j i 0
    rw [eq,card_product,card_univ,Fintype.card_fin]
    exact dvd_mul_right _ _
  · have eq : s = (univ.filter fun i => (i,0) ∈ s) ×ˢ univ := by
      ext ⟨i,j⟩
      simpa [point] using mono i j 0
    rw [eq,card_product,card_univ,Fintype.card_fin]
    exact dvd_mul_left _ _

theorem area_bound (s : Finset (Vertex n)) (r c : Fin (n+1))
    (hr : r ∉ mixed s true) (hc : c ∉ mixed s false) :
    min s.card sᶜ.card ≤ (mixed s true).card * (mixed s false).card := by
  have places (i j : Fin (n+1)) (h : (i,j) ∉ mixed s true ×ˢ mixed s false) :
      (i,j) ∈ s ↔ (r,c) ∈ s := by
    by_cases hi : i ∈ mixed s true
    · have hj : j ∉ mixed s false := fun hj => h (mem_product.mpr ⟨hi,hj⟩)
      exact (constant_line s false j hj i r).trans (constant_line s true r hr j c)
    · exact (constant_line s true i hi j c).trans (constant_line s false c hc i r)
  rw [← card_product]
  by_cases h : (r,c) ∈ s
  · apply le_trans (min_le_right _ _)
    apply card_le_card
    rintro ⟨i,j⟩ hij
    by_contra bad
    exact mem_compl.mp hij ((places i j bad).mpr h)
  · apply le_trans (min_le_left _ _)
    apply card_le_card
    rintro ⟨i,j⟩ hij
    by_contra bad
    exact h ((places i j bad).mp hij)

theorem balanced_boundary (s : Finset (Vertex n)) (nd : ¬ (n+1) ∣ s.card)
    (big : (n+1)^2 < 4 * min s.card sᶜ.card) :
    n + 2 ≤ Fintype.card (Boundary (inside s)) := by
  have mr := directions s nd true
  have mc := directions s nd false
  apply le_trans _ (mixed_le s)
  by_contra! small
  obtain ⟨r,_,hr⟩ := exists_mem_notMem_of_card_lt_card
    (show (mixed s true).card < (univ : Finset (Fin (n+1))).card by simp only [card_univ,Fintype.card_fin]; omega)
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card
    (show (mixed s false).card < (univ : Finset (Fin (n+1))).card by simp only [card_univ,Fintype.card_fin]; omega)
  have cap := area_bound s r c hr hc
  have total : (mixed s true).card + (mixed s false).card ≤ n+1 := by omega
  have sq := Nat.pow_le_pow_left total 2
  have amgm (a b : ℕ) : 4*a*b ≤ (a+b)^2 := by
    rcases le_total a b with h | h
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
  nlinarith [amgm (mixed s true).card (mixed s false).card]

def checkpoint (m : ℕ) := m * (m / 2) + 1

theorem checkpoint_bounds (m : ℕ) (hm : 3 ≤ m) :
    ¬ m ∣ checkpoint m ∧ m^2 < 4 * checkpoint m ∧ 4 * checkpoint m + m^2 < 4 * m^2 := by
  unfold checkpoint
  refine ⟨fun h => ?_,?_,?_⟩
  · have d := (Nat.dvd_add_iff_right (dvd_mul_right m (m/2))).mpr h
    have := Nat.dvd_one.mp d
    omega
  · have a : m ≤ 2*(m/2)+1 := by omega
    nlinarith [Nat.mul_le_mul_left m a]
  · have a : 2*(m/2) ≤ m := by omega
    nlinarith [Nat.mul_le_mul_left m a]

theorem checkpoint_boundary (hn : 2 ≤ n) (s : Finset (Vertex n))
    (size : s.card = checkpoint (n+1)) :
    n+2 ≤ Fintype.card (Boundary (inside s)) := by
  obtain ⟨nd,lo,hi⟩ := checkpoint_bounds (n+1) (by omega)
  apply balanced_boundary s (by rwa [size])
  rw [card_compl, size, show Fintype.card (Vertex n) = (n+1)^2 by simp [Vertex,pow_two]]
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
