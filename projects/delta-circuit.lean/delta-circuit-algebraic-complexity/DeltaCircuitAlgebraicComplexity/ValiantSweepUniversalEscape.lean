import DeltaCircuitAlgebraicComplexity.ValiantSweepSignatureFormula

/-! Any question supported on r slots costs at most w^(2r), regardless
of the table. Peeling the minority side in batches leaves a single
direction which is cheap for every possible partner simultaneously. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live ChoiceTree
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype Q] {d r b n : ℕ}
  {c e : Side} {S : Finset ℕ} {F : Ports Q d → K}

def marked (d : ℕ) (e : Side) := (range (d+1)).filter fun i => e i = true

theorem sparse_read (a : Q) (F : Ports Q d → K) (small : (marked d e).card ≤ r) :
    Readable e (Fintype.card Q ^ (2*r)) F := by
  let z : Side := fun _ => false
  have one : Separated (fun x y => F (join z x y)) 1 := by
    convert Separated.single F (fun _ : Ports Q d => (1 : K)) using 1
    funext x y
    have eq : join z x y = x := by ext i <;> simp [join,z]
    rw [eq,mul_one]
  have cap (k : ℕ) (hk : k ≤ 1) : (moved d z e k).card ≤ r := by
    apply le_trans _ small
    apply card_le_card_of_injOn (fun i : Fin d => i.val+k)
    · intro i hi
      exact mem_filter.mpr ⟨mem_range.mpr (show i.val+k < d+1 by omega),(mem_filter.mp hi).2.2⟩
    · intro i _ j _ h
      exact Fin.ext (Nat.add_right_cancel h)
  have le : transfer d e z ≤ 2*r := by
    have no (k : ℕ) : moved d e z k = ∅ := by ext i; simp [moved,z]
    simp only [transfer,fee,no,card_empty,zero_add]
    have := cap 0 (by decide)
    have := cap 1 (by decide)
    omega
  have pos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨a⟩
  exact ⟨_,Nat.pow_le_pow_right pos le,move_one a e one⟩

theorem sparse_switch (a : Q) (cheap : Fintype.card Q ^ (2*r) ≤ n)
    (small : (marked d e).card ≤ r) : switches F n e :=
  off_read (read_raise (sparse_read a F small) cheap) (fun _ _ => rfl)

def maskSlots (S : Finset ℕ) : Side := fun i => decide (i ∈ S)

theorem peel_slots (a : Q) (F : Ports Q d → K) (cheap : Fintype.card Q ^ (2*r) ≤ n)
    (c : Side) (b : ℕ) (small : S.card ≤ b*r) :
    ∃ T : ChoiceTree, T.leaves ≤ b+1 ∧ accepts (switches F n) T ∧
      directions c T (turnCut c (maskSlots S)) := by
  induction b generalizing S with
  | zero =>
    have emp : S = ∅ := card_eq_zero.mp (by simpa using small)
    exact ⟨leaf,le_rfl,trivial,Or.inl (by funext i; simp [turnCut,maskSlots,emp])⟩
  | succ b ih =>
    obtain ⟨A,hA,size⟩ := exists_subset_card_eq (show min S.card r ≤ S.card from min_le_left _ _)
    have rest : (S \ A).card ≤ b*r := by
      rw [card_sdiff_of_subset hA,size]
      rw [Nat.succ_mul] at small
      omega
    obtain ⟨T,le,ok,h⟩ := ih rest
    have sub : marked d (maskSlots A) ⊆ A := fun i hi => by
      simpa [maskSlots] using (mem_filter.mp hi).2
    refine ⟨fork (maskSlots A) T leaf, Nat.add_le_add_right le 1,
      ⟨sparse_switch a cheap ((card_le_card sub).trans (size.le.trans (min_le_right _ _))),ok,trivial⟩,
      _,(fun i => !(c i)),h,Or.inr rfl,?_⟩
    funext i
    by_cases hit : i ∈ A
    · simp [maskSlots,turnCut,hit,hA hit]
    · simp [maskSlots,turnCut,hit]

theorem simultaneous_escape (a : Q) (F : Ports Q d → K) (cheap : Fintype.card Q ^ (2*r) ≤ n)
    (c : Side) (b : ℕ) (size : (marked d c).card ≤ (b+1)*r) :
    ∃ T : ChoiceTree, T.leaves ≤ b+1 ∧ accepts (switches F n) T ∧
      ∃ v, directions c T v ∧ ∀ G : Ports Q d → K, ¬ Unfillable G v n := by
  obtain ⟨A,sub,cnt⟩ := exists_subset_card_eq
    (show min (marked d c).card (b*r) ≤ (marked d c).card from min_le_left _ _)
  obtain ⟨T,le,ok,h⟩ := peel_slots a F cheap c b (cnt.le.trans (min_le_right _ _))
  refine ⟨T,le,ok,_,h,fun G => sparse_switch a cheap ?_⟩
  have inc : marked d (turnCut c (maskSlots A)) ⊆ marked d c \ A := by
    intro i hi
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    by_cases ha : i ∈ A
    · simp [turnCut,maskSlots,ha,(mem_filter.mp (sub ha)).2] at hv
    · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi,by simpa [turnCut,maskSlots,ha] using hv⟩,ha⟩
  apply (card_le_card inc).trans
  rw [card_sdiff_of_subset sub,cnt]
  rw [Nat.succ_mul] at size
  omega

theorem rotation_needs_slots (a : Q) {f : J → Ports Q d → K} {B : Finset J}
    (rot : Rotation f B (switches F n) c (b+1) n)
    (cheap : Fintype.card Q ^ (2*r) ≤ n) : (b+1)*r < (marked d c).card := by
  by_contra! small
  obtain ⟨T,le,ok,v,hv,all⟩ := simultaneous_escape a F cheap c b small
  obtain ⟨k,_,hard⟩ := rot T le ok
  exact all (f k) (hard v hv)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
