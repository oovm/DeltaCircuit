import DeltaCircuitAlgebraicComplexity.ValiantSweepPartnerGroups

/-! Choose the expensive partners only after fixing the weighted
formula and the rectangle. Every one of them passes the source test. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {Q K : Type} [Field K] {d m t h : ℕ}

def ProfiledBoxes (f : Atom d t → Ports Q d → K) (m n r : ℕ) : Prop :=
  ∃ i, ∀ c, Fits i c → c 0 = true → m ≤ (boundary c d).card →
    ∃ (j : Atom d t) (L T : Ports Q d → Prop), let A := boxRow f i c L T
      i ≠ j ∧ (∀ x y, L x → T y → Off (join c x y)) ∧
      (∀ x y, ∑ s, A s x y = 0) ∧ BoxHigh (A j) (Fintype.card (Atom d t) * n) ∧
      (∃ k ∈ hardPartners A j n, PartnerProfile A j k n) ∧
      ∀ k ∈ hardPartners A j n, i ≠ k ∧ SourceTest f c L T i j k r ∧
        ∃ z, Off z ∧ f j z + f k z ≠ 0 ∧ ∃ l, l ≠ j ∧ l ≠ k ∧ f l z ≠ 0

theorem profiled_boxes {g : Atom d t → Ports Q d → K} {v : Atom d t → K}
    {s : Atom d t} {w : ℕ} (pure : Pure g) (rigid : Rigid g Off ∅ 0 s v)
    (wide : 2 ≤ w) (linked : LinkedBoxes (scaleAtoms g v) m (w^(h+1))) :
    ProfiledBoxes (scaleAtoms g v) m (w^(h+1)) (w^h) := by
  obtain ⟨i,hi⟩ := linked
  let _ : Nonempty (Atom d t) := ⟨i⟩
  refine ⟨i,fun c fits root large => ?_⟩
  obtain ⟨j,_,L,T,ij,_,_,off,zero,first,_,_⟩ := hi c fits root large
  refine ⟨j,L,T,ij,off,zero,first,partner_profile zero first,?_⟩
  intro k hk
  obtain ⟨kj,second⟩ := mem_hardPartners.mp hk
  have one := weighted_pure pure v i c fits
  have ik : i ≠ k := by
    rintro rfl
    exact (Nat.one_le_pow (h+1) w (by omega)).not_gt (second 1 (masked_cost L T (one.mul one)))
  obtain ⟨vi,vj⟩ := high_weights first
  refine ⟨ik,source_test ij ik kj.symm one zero ?_,rigid_partner_escape rigid ij ik kj.symm vi vj⟩
  exact fun r cost => (source_power wide Fintype.card_pos h).trans_lt (first r cost)

def ProfiledBoxTable (K : Type) [Field K] [Fintype Q] (d m h p t : ℕ) (a b : Q) : Prop :=
  (∃ c, WideAt d m t c) ∧
  ∃ (g : Atom d t → Ports Q d → K) (s : Atom d t) (v : Atom d t → K), Pure g ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z) ∧
    Rigid g Off ∅ 0 s v ∧
    Thick (combine g v) m (completionBudget (Fintype.card (Atom d t))
      (Fintype.card Q ^ ((p+(h+1))*2+1))) ∧
    ProfiledBoxes (scaleAtoms g v) m (Fintype.card Q ^ (h+1)) (Fintype.card Q ^ h)

theorem collapse_profiled_box_table (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ h d W : ℕ, let p := 8*k+1; let m := p+(p*3+(((p+(h+1))*2+1)*12+1)+1)
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ allowance d t < w^p ∧
          ∀ a b : Fin w, ProfiledBoxTable K d m h p t a b := by
  obtain ⟨k,all⟩ := collapse_rigid_box small
  refine ⟨k,fun h d W hd long => ?_⟩
  obtain ⟨w,t,wide,few,tab⟩ := all (h+1) d (W+1) hd long
  refine ⟨w,t,by omega,few,fun a b => ?_⟩
  obtain ⟨cuts,g,s,v,pure,eq,rigid,many,linked⟩ := tab a b
  refine ⟨cuts,g,s,v,pure,eq,rigid,many,profiled_boxes pure rigid ?_ linked⟩
  rw [Fintype.card_fin]
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
