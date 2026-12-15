import DeltaCircuitAlgebraicComplexity.ValiantSweepWindowPower

/-! A single anchor precedes all directions and all windows. After the
window is specified, both a partner and the entire fault set can be
fixed for more than a prescribed number of distinct addresses. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J W K : Type} [Field K] [Fintype W] [Fintype J]
  {d p L n m k N : ℕ} {S T : Finset (Fin d)} {f : J → Ports W d → K}
  {l : J → J} {a y : W} {i j : J}

def pattern (f : J → Ports W d → K) (i j : J) (T : Finset (Fin d)) :=
  (common f i j).filter fun z => breaksAt z = T

theorem pattern_partner (quiet : ∀ z, Off z → ∑ j, f j z = 0)
    (many : Fintype.card J * 2^d * N < (windowHits (f i) S k).card) :
    ∃ j, j ≠ i ∧ ∃ T ⊆ S, S.card < T.card+k ∧ N < (pattern f i j T).card := by
  let P := (univ : Finset (J × Finset (Fin d))).filter fun r =>
    r.1 ≠ i ∧ r.2 ⊆ S ∧ S.card < r.2.card + k
  let B := fun r : J × Finset (Fin d) => pattern f i r.1 r.2
  have sub : windowHits (f i) S k ⊆ P.biUnion B := by
    intro z hz
    obtain ⟨⟨off,inside,large⟩,nz⟩ := (mem_filter.mp hz).2
    have rest : ∑ j ∈ univ.erase i, f j z ≠ 0 := by
      intro zero
      have h := sum_erase_add univ (fun j => f j z) (mem_univ i)
      rw [zero,zero_add,quiet z off] at h
      exact nz h
    obtain ⟨j,hj,live⟩ := exists_ne_zero_of_sum_ne_zero rest
    exact mem_biUnion.mpr ⟨(j,breaksAt z),
      mem_filter.mpr ⟨mem_univ _,(mem_erase.mp hj).1,inside,large⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,off,nz,live⟩,rfl⟩⟩
  have count : P.card ≤ Fintype.card J * 2^d := by
    simpa [Fintype.card_prod,Fintype.card_finset] using card_le_univ P
  by_contra! rare
  have few (r) (hr : r ∈ P) : (B r).card ≤ N := by
    obtain ⟨ne,inside,large⟩ := (mem_filter.mp hr).2
    exact rare r.1 ne r.2 inside large
  exact many.not_ge ((card_le_card sub).trans ((card_biUnion_le_card_mul _ _ N few).trans
    (Nat.mul_le_mul_right _ count)))

def PatternLaw (f : J → Ports W d → K) (m p : ℕ) : Prop :=
  let w := Fintype.card W
  ∃ i, (∃ c, Route d m c ∧ ¬ Unfillable (f i) c (w^p)) ∧
    ∀ c, Route d m c → ¬ Unfillable (f i) c (w^p) →
    ∀ S ⊆ across d c, ∀ r : ℕ, 4*p+2+r ≤ S.card →
      ∃ j, j ≠ i ∧ ∃ T ⊆ S, S.card ≤ T.card + 2*p ∧
        w^(d+r) < (pattern f i j T).card

theorem window_patterns
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (hd : mergeWidth p L ≤ d)
    (pos : 1 ≤ L) (wide : 32 + 8*2^d ≤ Fintype.card W)
    (few : Fintype.card J ≤ Fintype.card W^p) (cap : Fintype.card J*n ≤ Fintype.card W^p) :
    PatternLaw (original f l) (mergeWidth p L) p := by
  obtain ⟨i,rich⟩ := persistent_diagonal eq ok hd pos (by omega) few cap
  obtain ⟨e,large,cheap⟩ := route_used ok i
  obtain ⟨U,read,agree⟩ := off_pick cheap
  have le := (Nat.mul_le_mul_right n (card_le_univ (routeFiber l i.val))).trans cap
  refine ⟨i,⟨e,large,off_read (read_raise read le) agree⟩,?_⟩
  intro c hc low S sub r size
  obtain ⟨H,cost,same⟩ := off_pick low
  have bound := window_scale (h := r+1) sub (by omega) cost (rich c hc H cost same) few wide
  have hits : windowHits H S (2*p+1) = windowHits (original f l i) S (2*p+1) := by
    ext z
    simp only [windowHits,mem_filter,mem_univ,true_and]
    exact and_congr_right fun h => by rw [same z h.1]
  rw [hits] at bound
  have quiet (z) (off : Off z) : ∑ j, original f l j z = 0 := by
    rw [fiber_sum,← eq,diagonal_input,ite_eq_right off]
  have cnt : Fintype.card ↥(occupied l)*2^d*Fintype.card W^(d+r) ≤
      Fintype.card J*Fintype.card W^(d+(r+1)) := by
    rw [← Nat.add_assoc d r 1,pow_succ,← mul_assoc,mul_right_comm (Fintype.card J)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (occupied_le l) (by omega))
  obtain ⟨j,ne,T,inc,sz,num⟩ := pattern_partner quiet (cnt.trans_lt bound)
  exact ⟨j,ne,T,inc,by omega,num⟩

omit [Fintype J] in
theorem pattern_hits (many : N < (pattern f i j T).card) {E : Finset (Ports W d)}
    (small : E.card ≤ N) :
    ∃ z ∉ E, Off z ∧ f i z ≠ 0 ∧ f j z ≠ 0 ∧ breaksAt z = T := by
  obtain ⟨z,hz,out⟩ := not_subset.mp (show ¬ pattern f i j T ⊆ E from
    fun sub => many.not_ge ((card_le_card sub).trans small))
  obtain ⟨both,eq⟩ := mem_filter.mp hz
  obtain ⟨bad,l,r⟩ := (mem_filter.mp both).2
  exact ⟨z,out,bad,l,r,eq⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
