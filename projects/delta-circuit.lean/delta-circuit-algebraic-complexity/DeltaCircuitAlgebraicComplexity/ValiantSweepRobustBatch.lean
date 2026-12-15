import DeltaCircuitAlgebraicComplexity.ValiantSweepErrorPair

/-! A fault set may depend on the proxy. The two batches resisting
every proxy are fixed first. No legal entry is included in the test. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {I W K : Type} [Field K] [Fintype W] {d b p v r : ℕ} {c : Side}
  {A : I → Finset (Fin d)} {H F : I → Ports W d → K}

def missesOn (F U : Ports W d → K) (T : Finset (Fin d)) :=
  univ.filter fun z => Off z ∧ breaksAt z = T ∧ F z ≠ U z

def RobustBatch (A : I → Finset (Fin d)) (c : Side) (b p v r : ℕ)
    (F : Ports W d → K) : Prop :=
  ∀ U, Readable c b U → ∃ i, ∃ T ⊆ A i, v ≤ T.card + 2*p ∧
    Fintype.card W^(d+r) < (missesOn F U T).card

theorem RobustBatch.expensive {g : Ports W d → K} (hard : RobustBatch A c b p v r g) :
    Unfillable g c b := by
  by_contra cheap
  obtain ⟨U,low,same⟩ := off_pick cheap
  obtain ⟨i,T,_,_,many⟩ := hard U low
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_lt_of_lt many)
  obtain ⟨bad,_,ne⟩ := (mem_filter.mp hz).2
  exact ne (same z bad).symm

variable [Fintype I]

theorem robust_of_other (quiet : ∀ z, Off z → ∑ i, H i z = 0)
    (rich : Fintype.card W^d < 2*(live line (fun z => ∑ i, H i z)).card)
    (same : ∀ i z, Off z → H i z = F i z)
    (native : ∀ i, WindowLow (A i) c b (H i))
    (cross : ∀ i, A i ⊆ across d c) (sz : ∀ i, (A i).card = v)
    (cap : b + (b + Fintype.card I*b) ≤ Fintype.card W^p)
    (few : Fintype.card I ≤ Fintype.card W^p) (wide : 32+8*2^d ≤ Fintype.card W)
    (size : 4*p+2+r ≤ v) (skip : I) :
    ∃ j, j ≠ skip ∧ RobustBatch A c b p v r (F j) := by
  by_contra! all
  have pick (j) : ∃ V, Readable c b V ∧ (j ≠ skip →
      ∀ i, ∀ T ⊆ A i, v ≤ T.card + 2*p →
        (missesOn (F j) V T).card ≤ Fintype.card W^(d+r)) := by
    by_cases h : j = skip
    · exact ⟨fun _ => 0,⟨0,Nat.zero_le _,Separated.zero⟩,fun ne => (ne h).elim⟩
    have fail := all j h
    unfold RobustBatch at fail
    push Not at fail
    obtain ⟨V,low,good⟩ := fail
    exact ⟨V,low,fun _ => good⟩
  choose V low good using pick
  obtain ⟨i,j,ne,T,inc,large,many⟩ :=
    error_pair quiet rich native cross sz low cap few wide size skip
  let D := fun k => H k - balance V skip k
  have hit (k) (out : k ≠ skip) (live : ∀ z ∈ pattern D i j T, D k z ≠ 0) : False := by
    have sub : pattern D i j T ⊆ missesOn (F k) (V k) T := by
      intro z hz
      obtain ⟨both,eq⟩ := mem_filter.mp hz
      have bad := (mem_filter.mp both).2.1
      have nz := live z hz
      simp only [D,Pi.sub_apply,balance,ite_eq_right out,sub_zero,same k z bad] at nz
      exact mem_filter.mpr ⟨mem_univ _,bad,eq,sub_ne_zero.mp nz⟩
    exact many.not_ge ((card_le_card sub).trans (good k out i T inc large))
  by_cases h : i = skip
  · exact hit j (ne.trans_eq h) fun _ hz => (mem_filter.mp (mem_filter.mp hz).1).2.2.2
  · exact hit i h fun _ hz => (mem_filter.mp (mem_filter.mp hz).1).2.2.1

theorem robust_batches (quiet : ∀ z, Off z → ∑ i, H i z = 0)
    (rich : Fintype.card W^d < 2*(live line (fun z => ∑ i, H i z)).card)
    (same : ∀ i z, Off z → H i z = F i z)
    (native : ∀ i, WindowLow (A i) c b (H i))
    (cross : ∀ i, A i ⊆ across d c) (sz : ∀ i, (A i).card = v)
    (cap : b + (b + Fintype.card I*b) ≤ Fintype.card W^p)
    (few : Fintype.card I ≤ Fintype.card W^p) (wide : 32+8*2^d ≤ Fintype.card W)
    (size : 4*p+2+r ≤ v) :
    ∃ i j, i ≠ j ∧ RobustBatch A c b p v r (F i) ∧ RobustBatch A c b p v r (F j) := by
  have pair := robust_of_other quiet rich same native cross sz cap few wide size
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (live line (fun z => ∑ i, H i z)).card by omega)
  have nz : ∑ i, H i (line x) ≠ 0 := (mem_filter.mp hx).2
  obtain ⟨k,_,_⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨i,_,hard⟩ := pair k
  obtain ⟨j,ne,other⟩ := pair i
  exact ⟨i,j,ne.symm,hard,other⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
