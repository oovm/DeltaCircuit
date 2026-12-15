import DeltaCircuitAlgebraicComplexity.ValiantSweepMergeFormula

/-! Split only on tests that actually distinguish two signatures.
No closure of the permitted directions under Boolean operations is needed. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live ChoiceTree
open scoped Classical

abbrev CutCode (P : Side → Prop) := {e // P e} → Bool

def cutCode (P : Side → Prop) (i : ℕ) : CutCode P := fun e => e.val i

def codeSet (P : Side → Prop) (d : ℕ) := (range (d+1)).image (cutCode P)

variable {P : Side → Prop} {S : Finset (CutCode P)}

theorem signature_split (many : 1 < S.card) :
    ∃ e : {e // P e}, (S.filter fun x => x e = false).Nonempty ∧
      (S.filter fun x => x e = true).Nonempty := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp many
  obtain ⟨e,he⟩ := Function.ne_iff.mp ne
  refine ⟨e,?_⟩
  cases a : x e <;> cases b : y e
  · exact (he (a.trans b.symm)).elim
  · exact ⟨⟨x,mem_filter.mpr ⟨hx,a⟩⟩,⟨y,mem_filter.mpr ⟨hy,b⟩⟩⟩
  · exact ⟨⟨y,mem_filter.mpr ⟨hy,b⟩⟩,⟨x,mem_filter.mpr ⟨hx,a⟩⟩⟩
  exact (he (a.trans b.symm)).elim

theorem signature_tree (c : Side) (nonempty : S.Nonempty) :
    ∃ T : ChoiceTree, T.leaves = S.card ∧ accepts P T ∧
      ∀ b : CutCode P → Bool, ∃ v, directions c T v ∧
        ∀ i, cutCode P i ∈ S → v i = (c i ^^ b (cutCode P i)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases many : 1 < S.card
    · obtain ⟨e,hl,hr⟩ := signature_split many
      let L := S.filter fun x => x e = false
      let R := S.filter fun x => x e = true
      have cnt : L.card + R.card = S.card := by
        simpa only [L,R,Bool.not_eq_false] using card_filter_add_card_filter_not (s := S)
          (fun x : CutCode P => x e = false)
      obtain ⟨l,nl,al,vl⟩ := ih L (ssubset_iff_of_subset (filter_subset _ _) |>.mpr
        (by obtain ⟨x,hx⟩ := hr; exact ⟨x,(mem_filter.mp hx).1,by simp [(mem_filter.mp hx).2]⟩)) hl
      obtain ⟨r,nr,ar,vr⟩ := ih R (ssubset_iff_of_subset (filter_subset _ _) |>.mpr
        (by obtain ⟨x,hx⟩ := hl; exact ⟨x,(mem_filter.mp hx).1,by simp [(mem_filter.mp hx).2]⟩)) hr
      refine ⟨fork e.val l r,by rw [leaves,nl,nr,cnt],⟨e.property,al,ar⟩,fun b => ?_⟩
      obtain ⟨u,hu,eu⟩ := vl b
      obtain ⟨w,hw,ew⟩ := vr b
      refine ⟨_,⟨u,w,hu,hw,rfl⟩,fun i hi => ?_⟩
      cases h : e.val i
      · simpa only [h,Bool.false_eq_true,ite_false] using eu i (mem_filter.mpr ⟨hi,h⟩)
      · simpa only [h,ite_true] using ew i (mem_filter.mpr ⟨hi,h⟩)
    have pos := card_pos.mpr nonempty
    obtain ⟨x,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    refine ⟨leaf,by simp [leaves],trivial,fun b => ?_⟩
    refine ⟨fun i => c i ^^ b x,?_,fun i hi => by rw [mem_singleton.mp hi]⟩
    cases h : b x with
    | false => exact .inl (by funext i; simp)
    | true => exact .inr (by funext i; simp)

theorem tree_function {c v : Side} {T : ChoiceTree} (ok : accepts P T) (hv : directions c T v) :
    ∃ b : CutCode P → Bool, ∀ i, v i = (c i ^^ b (cutCode P i)) := by
  induction T generalizing v with
  | leaf =>
    rcases hv with rfl | rfl
    · exact ⟨fun _ => false,fun i => by simp⟩
    exact ⟨fun _ => true,fun i => by simp⟩
  | fork e l r il ir =>
    rw [accepts] at ok
    rw [directions] at hv
    obtain ⟨u,w,hu,hw,rfl⟩ := hv
    obtain ⟨a,ha⟩ := il ok.2.1 hu
    obtain ⟨b,hb⟩ := ir ok.2.2 hw
    refine ⟨fun x => if x ⟨e,ok.1⟩ then b x else a x,fun i => ?_⟩
    cases h : e i <;> simp [cutCode,h,ha,hb]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
