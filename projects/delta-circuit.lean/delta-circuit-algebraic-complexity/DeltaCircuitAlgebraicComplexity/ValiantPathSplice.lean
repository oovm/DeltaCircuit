import DeltaCircuitAlgebraicComplexity.ValiantLiveRows

/-! Each index is a full legal path. A splice can fail only where the
two paths disagree on a state and the layout changes sides. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
open Mixed Profile Finset
open scoped Classical

abbrev PathWord (Q : Type) (d : ℕ) := Fin d → Q
abbrev Input (Q : Type) := ℕ → Q × Q

variable {Q K : Type} [Field K] {d m p : ℕ}

def extend (a : Q) (x : PathWord Q d) (i : ℕ) := if h : i < d then x ⟨i,h⟩ else a

def legal (a b : Q) (x : PathWord Q d) : Input Q :=
  fun i => (extend a x i, if i = 0 then b else extend a x (i-1))

def splice (a b : Q) (c : ℕ → Bool) (x y : PathWord Q d) : Input Q :=
  fun i => if c i then legal a b y i else legal a b x i

def faults (d : ℕ) (e : Input Q) : Finset (Fin d) :=
  univ.filter (fun i => (e (i.val+1)).2 ≠ (e i.val).1)

def across (d : ℕ) (c : ℕ → Bool) :=
  univ.filter (fun i : Fin d => c i.val ≠ c (i.val+1))

theorem across_card (d : ℕ) (c : ℕ → Bool) :
    (across d c).card = (boundary c d).card := by
  have eq : (across d c).image Fin.val = boundary c d := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_range.mpr j.isLt,(mem_filter.mp hj).2⟩
    · intro h
      obtain ⟨hi,ne⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨⟨i,mem_range.mp hi⟩,mem_filter.mpr ⟨mem_univ _,ne⟩,rfl⟩
  rw [← eq,card_image_of_injective _ Fin.val_injective]

theorem broken (a b : Q) (c : ℕ → Bool) (x y : PathWord Q d) :
    faults d (splice a b c x y) = (across d c).filter (fun i => x i ≠ y i) := by
  ext i
  cases h : c i.val <;> cases k : c (i.val+1) <;>
    simp [faults,splice,across,legal,extend,h,k]
  exact ne_comm

theorem clean (K : Type) [Field K] (a b : Q) (x : PathWord Q d) :
    target K (List.range (d+1)) a b (legal a b x) = 1 := by
  simp [target,wires_range,legal,extend]

theorem wrong (K : Type) [Field K] {e : Input Q} (a b : Q)
    (bad : (faults d e).Nonempty) : target K (List.range (d+1)) a b e = 0 := by
  obtain ⟨i,hi⟩ := bad
  have no : ¬ wires e (List.range (d+1)) a b :=
    fun h => (mem_filter.mp hi).2 (((wires_range _ _ _ _).mp h).2.2 i.val i.isLt)
  simp [target,no]

theorem picked (a b : Q) (c : ℕ → Bool) (d : ℕ) :
    Local c (fun x y : PathWord Q d => pick (splice a b c x y)) := by
  intro i
  constructor <;> intro h x y z <;> simp [pick,splice,h]

variable [Fintype Q]

def fixedAt (x : PathWord Q d) (T : Finset (Fin d)) :=
  univ.filter (fun y : PathWord Q d => ∀ i ∈ T, x i = y i)

theorem fixed_card (x : PathWord Q d) (T : Finset (Fin d)) :
    (fixedAt x T).card ≤ Fintype.card Q ^ (d - T.card) := by
  let f := fun y : ↥(fixedAt x T) => fun i : {i // i ∉ T} => y.val i.val
  have inj : Function.Injective f := by
    intro y z eq
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ T
    · exact ((mem_filter.mp y.property).2 i hi).symm.trans ((mem_filter.mp z.property).2 i hi)
    · exact congrFun eq ⟨i,hi⟩
  simpa [Fintype.card_fun,Fintype.card_subtype_compl] using Fintype.card_le_of_injective f inj

def near (S : Finset (Fin d)) (p : ℕ) (x : PathWord Q d) :=
  (S.powersetCard p).biUnion (fixedAt x)

theorem near_card (S : Finset (Fin d)) (p : ℕ) (x : PathWord Q d) :
    (near S p x).card ≤ S.card.choose p * Fintype.card Q ^ (d-p) := by
  rw [← card_powersetCard]
  exact card_biUnion_le_card_mul _ _ _ fun T h =>
    (fixed_card x T).trans (by rw [(mem_powersetCard.mp h).2])

theorem far {S : Finset (Fin d)} {c : ℕ → Bool} (hs : S ⊆ across d c) (a b : Q)
    {x y : PathWord Q d} (h : y ∉ near S p x) :
    S.card < (faults d (splice a b c x y)).card + p := by
  have few : (S.filter (fun i => x i = y i)).card < p := by
    by_contra! le
    obtain ⟨T,sub,card⟩ := exists_subset_card_eq le
    exact h (mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨sub.trans (filter_subset _ _),card⟩,
      mem_filter.mpr ⟨mem_univ _,fun i hi => (mem_filter.mp (sub hi)).2⟩⟩)
  have split := card_filter_add_card_filter_not (s := S) (fun i => x i = y i)
  rw [broken]
  have le := card_le_card (filter_subset_filter (fun i => x i ≠ y i) hs)
  rw [← split,Nat.add_comm]
  exact Nat.add_lt_add_of_le_of_lt le few

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
