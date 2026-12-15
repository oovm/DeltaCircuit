import DeltaCircuitAlgebraicComplexity.ValiantWireWeighted

/-! Use the rank of the actual subtotal, after arbitrary cancellations.
Factorization is performed only after fixing the new cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset Matrix
open scoped Classical

variable {K X Y E I : Type} [Field K] [Fintype X] [Fintype Y] [Fintype E] [Fintype I]
  {w : ℕ}

theorem factor_rank (f : X → Y → K) : Separated f (Matrix.of f).rank := by
  let M := Matrix.of f
  let S := Submodule.span K (Set.range M.col)
  let col (y : Y) : S := ⟨M.col y,Submodule.subset_span (Set.mem_range_self y)⟩
  let B := Module.finBasis K S
  refine ⟨Fin (Module.finrank K S),inferInstance,fun i x => (B i).val x,
    fun i y => (B.repr (col y)) i,?_,?_⟩
  · rw [Fintype.card_fin,Matrix.rank_eq_finrank_span_cols]
  · intro x y
    have e := congrArg (fun v : S => v.val x) (B.sum_repr (col y))
    simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,
      smul_eq_mul] at e
    refine e.symm.trans ?_
    exact sum_congr rfl fun i _ => mul_comm _ _

def cutRank (a : Ends E Bool) (F : Ends E (Fin w) → K) : ℕ :=
  (Matrix.of fun x y => F (splice a x y)).rank

theorem cutRank_le {a : Ends E Bool} {F : Ends E (Fin w) → K} {n : ℕ}
    (low : Separated (fun x y => F (splice a x y)) n) : cutRank a F ≤ n :=
  low.rank_le

/-- A factorization gives the prescribed subtotal on every input, even
when the frozen background differs from every tested input. -/
theorem factor_cut (a : Ends E Bool) (F : Ends E (Fin w) → K) (o : Ends E (Fin w)) :
    ∃ (T : Type) (_ : Fintype T) (u v : T → Ends E (Fin w) → K),
      Fintype.card T = cutRank a F ∧
      ∀ z, F z = ∑ i, u i (splice a z o) * v i (splice a o z) := by
  obtain ⟨T,ft,u,v,size,eq⟩ := factor_rank (fun x y => F (splice a x y))
  refine ⟨T,ft,u,v,size,fun z => ?_⟩
  simpa only [splice_left,splice_right,splice_same] using eq (splice a z o) (splice a o z)

theorem rerank (F : I → Ends E (Fin w) → K) (eq : ∀ z, agree K z = ∑ i, F i z)
    (a : I → Ends E Bool) (o : Ends E (Fin w)) :
    ∃ (T : I → Type) (_ : ∀ i, Fintype (T i)),
      (∀ i, Fintype.card (T i) = cutRank (a i) (F i)) ∧
      Realizes K (fun p : Σ i, T i => a p.1) o := by
  choose T ft u v size test using fun i => factor_cut (a i) (F i) o
  let : ∀ i, Fintype (T i) := ft
  refine ⟨T,ft,size,fun p => u p.1 p.2,fun p => v p.1 p.2,fun z => ?_⟩
  rw [eq,Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => test i z

variable {J D : Type} [Fintype J] [Fintype D] {time : J → ℕ}
  {d : I → J} {b : I → Bool} {B : I → J → Prop} {r : I → Ends (J × D) Bool}

theorem actual_layer (F : I → Ends (J × D) (Fin w) → K)
    (eq : ∀ z, agree K z = ∑ i, F i z) (plan : Timed r time d b B) (pos : 0 < w) :
    ∃ k, w ^ Fintype.card D ≤
      ∑ i, if time (d i) = k then cutRank (r i) (F i) else 0 := by
  let o : Ends (J × D) (Fin w) := (fun _ => ⟨0,pos⟩,fun _ => ⟨0,pos⟩)
  obtain ⟨T,ft,size,h⟩ := rerank F eq r o
  have next : Timed (fun p : Σ i, T i => r p.1) time (fun p => d p.1)
      (fun p => b p.1) (fun p => B p.1) :=
    ⟨fun p => plan.rows p.1,fun p => plan.block p.1,
      fun p => plan.cols p.1,fun p => plan.seen p.1⟩
  obtain ⟨k,le⟩ := h.timed next
  refine ⟨k,le.trans_eq ((tagged_layer_size T (fun i => time (d i)) k).trans ?_)⟩
  exact sum_congr rfl fun i _ => by rw [size i]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
