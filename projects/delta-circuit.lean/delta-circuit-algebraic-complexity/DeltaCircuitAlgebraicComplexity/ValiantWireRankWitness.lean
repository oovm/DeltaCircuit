import DeltaCircuitAlgebraicComplexity.ValiantWireCommonSubtotal

/-! Arbitrary sums and groupings, with the original rank budget retained. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K E I H J D : Type} [Field K] [Fintype I] [Fintype E] [Fintype H]
  [Fintype J] [Fintype D] {m w b : ℕ}

/-- Group first, so that cancellation within each group is visible under
every read. The rank cost under its own cut never exceeds the input cost. -/
theorem group_ranks (F : I → Ends E (Fin w) → K)
    (eq : ∀ z, agree K z = ∑ i, F i z) (g : I → H)
    (a : H → Ends E Bool) (r : I → ℕ)
    (low : ∀ i, Separated (fun x y => F i (splice (a (g i)) x y)) (r i)) :
    let G := fun j z => ∑ i ∈ univ.filter (fun i => g i = j), F i z
    (∀ z, agree K z = ∑ j, G j z) ∧
    (∑ j, cutRank (a j) (G j)) ≤ ∑ i, r i := by
  intro G
  constructor
  · intro z
    rw [eq]
    exact (sum_fiberwise univ g (fun i => F i z)).symm
  · refine le_trans ?_ (le_of_eq (sum_fiberwise univ g r))
    apply sum_le_sum
    intro j _
    apply cutRank_le
    apply Chain.Live.separated_batch (F := fun i x y => F i (splice (a j) x y))
    intro i hi
    rw [← (mem_filter.mp hi).2]
    exact low i

theorem grouped_witness [Nonempty J] (time : J → ℕ) (pos : 0 < w) (p : ℕ)
    (small : b * w ^ p < w ^ Fintype.card D)
    (a : H → Ends (J × D) Bool) (F : H → Ends (J × D) (Fin w) → K)
    (wide : ∀ j, m ≤ crossings (a j))
    (eq : ∀ z, agree K z = ∑ j, F j z)
    (cap : (∑ j, cutRank (a j) (F j)) ≤ b) :
    ∃ (a : Ends (J × D) Bool) (F : Ends (J × D) (Fin w) → K),
      m ≤ crossings a ∧ F ≠ 0 ∧ cutRank a F ≤ b ∧
      ∀ r j s B, ReadAt time r j s B → cutRank a F * w ^ p < cutRank r F := by
  obtain ⟨j,nz,forces⟩ := common_multiple time F eq pos
    (fun j => cutRank (a j) (F j)) p ((Nat.mul_le_mul_right _ cap).trans_lt small)
  exact ⟨a j,F j,wide j,nz,
    (single_le_sum (f := fun j => cutRank (a j) (F j)) (fun _ _ => Nat.zero_le _)
      (mem_univ j)).trans cap,forces⟩

theorem WireSum.grouped (h : WireSum K E m w b) :
    ∃ (H : Type) (_ : Fintype H) (a : H → Ends E Bool)
      (F : H → Ends E (Fin w) → K), (∀ j, m ≤ crossings (a j)) ∧
      (∀ z, agree K z = ∑ j, F j z) ∧ (∑ j, cutRank (a j) (F j)) ≤ b := by
  obtain ⟨I,fi,c,G,r,wide,low,eq,cost⟩ := h
  let T := {a : Ends E Bool // m ≤ crossings a}
  let g : I → T := fun i => ⟨c i,wide i⟩
  obtain ⟨sum,le⟩ := group_ranks G eq g Subtype.val r low
  exact ⟨T,inferInstance,Subtype.val,_,fun j => j.property,sum,le.trans cost⟩

theorem WireSum.witness [Nonempty J] (h : WireSum K (J × D) m w b)
    (time : J → ℕ) (pos : 0 < w) (p : ℕ) (small : b * w ^ p < w ^ Fintype.card D) :
    ∃ (a : Ends (J × D) Bool) (F : Ends (J × D) (Fin w) → K),
      m ≤ crossings a ∧ F ≠ 0 ∧ cutRank a F ≤ b ∧
      ∀ r j s B, ReadAt time r j s B → cutRank a F * w ^ p < cutRank r F := by
  obtain ⟨H,fh,a,F,wide,eq,cap⟩ := h.grouped
  exact grouped_witness time pos p small a F wide eq cap

/-- Change the names of wires; the order is chosen by the test, not by
the original implementation. -/
theorem WireSum.reindex {T : Type} [Fintype T] (h : WireSum K E m w b) (e : T ≃ E) :
    WireSum K T m w b := by
  obtain ⟨I,fi,c,F,r,wide,low,eq,cost⟩ := h
  let a (i : I) : Ends T Bool := ((c i).1 ∘ e,(c i).2 ∘ e)
  let lift (x : Ends T (Fin w)) : Ends E (Fin w) := (x.1 ∘ e.symm,x.2 ∘ e.symm)
  refine ⟨I,fi,a,fun i => F i ∘ lift,r,?_,?_,?_,cost⟩
  · intro i
    refine (wide i).trans_eq ?_
    unfold crossings
    rw [card_filter,card_filter]
    exact (Equiv.sum_comp e (fun j => if (c i).1 j ≠ (c i).2 j then 1 else (0 : ℕ))).symm
  · intro i
    obtain ⟨A,fa,u,v,size,sep⟩ := low i
    refine ⟨A,fa,fun j => u j ∘ lift,fun j => v j ∘ lift,size,fun x y => ?_⟩
    have move : lift (splice (a i) x y) = splice (c i) (lift x) (lift y) := by
      apply Prod.ext <;> funext k <;> simp [lift,a,splice]
    exact (congrArg (F i) move).trans (sep (lift x) (lift y))
  · intro z
    refine Eq.trans ?_ (eq (lift z))
    have iff : (lift z).1 = (lift z).2 ↔ z.1 = z.2 := by
      constructor
      · intro t
        funext j
        simpa [lift] using congrFun t (e j)
      · intro t
        simp [lift,t]
    by_cases hz : z.1 = z.2 <;> simp [agree,iff,hz]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
