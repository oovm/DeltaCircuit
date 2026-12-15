import DeltaCircuitAlgebraicComplexity.ValiantSweepRobustBatch

/-! A window test only observes exact fault sets. Small error on all
of them forces a small diagonal for a locally cheap difference. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {I W K : Type} [Field K] [Fintype W] {d p r G : ℕ}
  {S : Finset (Fin d)} {c : Side} {F H U : Ports W d → K}

def Accurate (S : Finset (Fin d)) (p r : ℕ) (F U : Ports W d → K) : Prop :=
  ∀ T ⊆ S, S.card ≤ T.card + 2*p → (missesOn F U T).card ≤ Fintype.card W^(d+r)

theorem Accurate.hits (ok : Accurate S p r F U) :
    (windowHits (F - U) S (2*p+1)).card ≤ 2^d * Fintype.card W^(d+r) := by
  let P := S.powerset.filter fun T => S.card ≤ T.card+2*p
  have sub : windowHits (F - U) S (2*p+1) ⊆ P.biUnion (missesOn F U) := by
    intro z hz
    obtain ⟨⟨off,inside,sz⟩,ne⟩ := (mem_filter.mp hz).2
    exact mem_biUnion.mpr ⟨breaksAt z,mem_filter.mpr ⟨mem_powerset.mpr inside,by omega⟩,
      mem_filter.mpr ⟨mem_univ _,off,rfl,sub_ne_zero.mp ne⟩⟩
  have bound (T) (ht : T ∈ P) := ok T (mem_powerset.mp (mem_filter.mp ht).1) (mem_filter.mp ht).2
  have cnt : P.card ≤ 2^d := by simpa [Fintype.card_finset] using card_le_univ P
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ bound).trans
    (Nat.mul_le_mul_right _ cnt))

theorem Accurate.difference (ok : Accurate S p r F U) (same : ∀ z, Off z → H z = F z) :
    (windowHits (H - U) S (2*p+1)).card ≤ 2^d * Fintype.card W^(d+r) := by
  have eq : windowHits (H - U) S (2*p+1) = windowHits (F - U) S (2*p+1) := by
    ext z
    simp only [windowHits,mem_filter,mem_univ,true_and,Pi.sub_apply]
    exact and_congr_right fun h => by rw [same z h.1]
  rw [eq]
  exact ok.hits

theorem Accurate.total [Fintype I] {f u : I → Ports W d → K}
    (ok : ∀ i, Accurate S p r (f i) (u i)) (quiet : ∀ z, Off z → ∑ i, f i z = 0) :
    (windowHits (fun z => ∑ i, u i z) S (2*p+1)).card ≤
      Fintype.card I * (2^d * Fintype.card W^(d+r)) := by
  let R := fun i => windowHits (f i - u i) S (2*p+1)
  have sub : windowHits (fun z => ∑ i, u i z) S (2*p+1) ⊆ univ.biUnion R := by
    intro z hz
    obtain ⟨inside,nz⟩ := (mem_filter.mp hz).2
    have ne : ∑ i, (f i z - u i z) ≠ 0 := by
      rw [sum_sub_distrib,quiet z inside.1,zero_sub]
      exact neg_ne_zero.mpr nz
    obtain ⟨i,hi,h⟩ := exists_ne_zero_of_sum_ne_zero ne
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,inside,h⟩⟩
  exact (card_le_card sub).trans (by
    rw [← card_univ]
    exact card_biUnion_le_card_mul _ _ _ (fun i _ => (ok i).hits))

theorem sparse_diagonal (sub : S ⊆ across d c) (size : 4*p+2+r ≤ S.card)
    (low : WindowLow S c (Fintype.card W^p) H)
    (few : G ≤ Fintype.card W^p) (wide : 32+8*2^d ≤ Fintype.card W)
    (rare : (windowHits H S (2*p+1)).card ≤ G * (2^d * Fintype.card W^(d+r))) :
    2*G*(live line H).card ≤ Fintype.card W^d := by
  by_contra! many
  have over := window_scale_of_rank (h := r+1) sub (by omega) low many few wide
  apply over.not_ge
  apply rare.trans
  rw [← Nat.add_assoc d r 1,pow_succ,mul_comm (2^d)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
