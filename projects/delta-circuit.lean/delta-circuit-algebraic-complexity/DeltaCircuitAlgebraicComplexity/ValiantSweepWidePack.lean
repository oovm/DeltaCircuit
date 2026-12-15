import DeltaCircuitAlgebraicComplexity.ValiantSweepWidePrice

/-! Turn an arbitrary tree of cut decompositions into one subtotal per physical cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Matrix
open scoped Classical

open Finset Live

variable {K Q J : Type} [Field K] {d m p w t : ℕ}

variable {f : Ports (Fin w) d → K} {r : ℕ}

theorem orient_part {c : Side} (wide : m ≤ (boundary c d).card)
    (low : Separated (cutTable c f) r) :
    ∃ e : Side, e 0 = true ∧ m ≤ (boundary e d).card ∧ Separated (cutTable e f) r := by
  by_cases h : c 0 = true
  · exact ⟨c,h,wide,low⟩
  let e : Side := fun i => !(c i)
  have same : boundary e d = boundary c d := by simp [boundary,e]
  refine ⟨e,by simp [e,h],by rwa [same],?_⟩
  obtain ⟨A,inst,u,v,n,eq⟩ := low
  refine ⟨A,inst,v,u,n,fun x y => ?_⟩
  have flip : join e x y = join c y x := by
    apply Prod.ext <;> funext i
    · cases h : c i.val <;> simp [join,e,h]
    · cases h : c (i.val+1) <;> simp [join,e,h]
  have t : cutTable e f x y = cutTable c f y x := congrArg f flip
  rw [t,eq]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- Flatten the binary addition tree without requiring its intermediate
values to be nonzero. Each leaf pays once, with either orientation. -/
theorem WideSum.unpack (h : WideSum m f r) :
    ∃ (I : Type) (_ : Fintype I) (c : I → Side) (g : I → Ports (Fin w) d → K) (b : I → ℕ),
      (∀ i, c i 0 = true) ∧ (∀ i, m ≤ (boundary (c i) d).card) ∧
      (∀ i, Separated (cutTable (c i) (g i)) (b i)) ∧
      (∀ z, ∑ i, g i z = f z) ∧ ∑ i, b i = r := by
  induction h with
  | @part c f r wide low =>
    obtain ⟨e,root,w,h⟩ := orient_part wide low
    exact ⟨Unit,inferInstance,fun _ => e,fun _ => f,fun _ => r,
      fun _ => root,fun _ => w,fun _ => h,by simp,by simp⟩
  | add _ _ left right =>
    obtain ⟨I,ii,c,g,b,root,w,h,eq,s⟩ := left
    obtain ⟨J,jj,e,u,a,root',w',h',eq',s'⟩ := right
    refine ⟨I ⊕ J,inferInstance,Sum.elim c e,Sum.elim g u,Sum.elim b a,
      ?_,?_,?_,?_,?_⟩
    · rintro (i|i)
      · exact root i
      · exact root' i
    · rintro (i|i)
      · exact w i
      · exact w' i
    · rintro (i|i)
      · exact h i
      · exact h' i
    · intro z
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,eq,eq',Pi.add_apply]
    · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,s,s']

theorem WideSum.pack (h : WideSum m f r) :
    ∃ (F : Directions d m → Ports (Fin w) d → K) (R : Directions d m → ℕ),
      (∀ z, ∑ v, F v z = f z) ∧ (∑ v, R v) = r ∧
      ∀ v, Separated (cutTable (routeSide v.val) (F v)) (R v) := by
  obtain ⟨I,inst,c,g,b,root,wid,low,eq,s⟩ := h.unpack
  obtain ⟨F,R,t,l,p⟩ := pack_directions g b c root wid low
  exact ⟨F,R,fun z => (t z).trans (eq z),l.trans s,p⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
