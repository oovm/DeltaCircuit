import DeltaCircuitAlgebraicComplexity.ValiantSweepSliceCentre

/-! Finite routing patterns bound the number of independent choices.
Pool the candidates at each pin, charging the two ends together.
The opponent is then fixed before its own subspaces are chosen. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W K J I : Type} [Field K] [Fintype W] [Fintype J] [Fintype I]
  {d m n b k s : ℕ} {f : J → Ports W d → K} {l : J → J}
  {F : I → Ports W d → K} {c : Side}

theorem exclusive_count (ok : Routed f m n l) (ex : Exclusive f m n l) :
    Fintype.card ↥(occupied l) ≤ 2^d := by
  choose dir large cheap using route_used ok
  let code := fun (i : ↥(occupied l)) (a : Fin d) => dir i (a.val+1)
  have inj : Function.Injective code := by
    intro i j h
    have same (a : ℕ) (ha : a ≤ d) : dir i a = dir j a := by
      cases a with
      | zero => exact (large i).1.trans (large j).1.symm
      | succ a => exact congrFun h ⟨a,ha⟩
    have glue (x y : Ports W d) : join (dir i) x y = join (dir j) x y := by
      apply Prod.ext <;> funext a
      · simp only [join,same a.val a.isLt.le]
      · simp only [join,same (a.val+1) a.isLt]
    obtain ⟨H,⟨t,le,rep⟩,agree⟩ := off_pick (cheap i)
    have eq : cutTable (dir i) H = cutTable (dir j) H := by
      funext x y
      exact congrArg H (glue x y)
    rw [eq] at rep
    have paid : CheapAt f l n i (dir j) := off_read ⟨t,le,rep⟩ agree
    exact Subtype.ext (ex (dir j) (large j) i.val i.property j.val j.property paid (cheap j))
  simpa using Fintype.card_le_of_injective code inj

def jointDim (U : Pin d → Submodule K (W → K)) (a : Fin d) : ℕ :=
  Module.finrank K (U (a,false)) + Module.finrank K (U (a,true))

def pool (V : I → Pin d → Submodule K (W → K)) (S : Finset I) (j : Pin d) :=
  S.sup (fun i => V i j)

omit [Fintype I] in
theorem joint_span_le (V : I → Pin d → Submodule K (W → K)) (S : Finset I) (a : Fin d) :
    jointDim (pool V S) a ≤ ∑ i ∈ S, jointDim (V i) a := by
  induction S using Finset.induction_on with
  | empty =>
    have zero (j : Pin d) : pool V ∅ j = ⊥ := Finset.sup_empty
    unfold jointDim
    rw [zero,zero]
    simp
  | @insert i S hi ih =>
    have dim (j : Pin d) := Submodule.finrank_sup_add_finrank_inf_eq (V i j) (pool V S j)
    rw [sum_insert hi]
    have upd (j) : pool V (insert i S) j = V i j ⊔ pool V S j := sup_insert
    simp only [jointDim] at ih ⊢
    rw [upd,upd]
    have left := dim (a,false)
    have right := dim (a,true)
    omega

omit [Fintype W] in
theorem SliceLower.restrict {U V : Pin d → Submodule K (W → K)} {H : Ports W d → K}
    (hard : SliceLower H c b U) (inc : ∀ j, V j ≤ U j) : SliceLower H c b V := by
  intro G n low T g S free
  apply hard G n low T g S
  intro i hi
  obtain ⟨j,slice⟩ := free i hi
  exact ⟨j,fun z => inc j (slice z)⟩

def SliceChallenge (F : I → Ports W d → K) (c : Side) (b s : ℕ) (centre : I) : Prop :=
  ∀ U : Pin d → Submodule K (W → K), (∀ a, s + jointDim U a ≤ Fintype.card W) →
    ∃ i, i ≠ centre ∧ SliceLower (F i) c b U

def SliceLocked (F : I → Ports W d → K) (c : Side) (b k : ℕ) (centre : I) : Prop :=
  ∃ i, i ≠ centre ∧ ∀ U : Pin d → Submodule K (W → K), (∀ a, jointDim U a ≤ k) →
    SliceLower (F i) c b U

theorem choose_slice_opponent {centre : I} (test : SliceChallenge F c b s centre)
    (room : s + (Fintype.card I - 1)*k ≤ Fintype.card W) : SliceLocked F c b k centre := by
  unfold SliceLocked
  by_contra! fail
  let S := (univ : Finset I).erase centre
  have pick (i : ↥S) := fail i.val (mem_erase.mp i.property).1
  choose V limit cheap using pick
  let U := pool V univ
  have cap (a) : s + jointDim U a ≤ Fintype.card W := by
    have le := (joint_span_le V univ a).trans (sum_le_sum (fun i _ => limit i a))
    have size : Fintype.card ↥S = Fintype.card I - 1 := by
      rw [Fintype.card_coe,show S = univ.erase centre from rfl,card_erase_of_mem (mem_univ _),card_univ]
    simp only [sum_const,card_univ,smul_eq_mul,size] at le
    exact (Nat.add_le_add_left le s).trans room
  obtain ⟨i,ne,hard⟩ := test U cap
  let j : ↥S := ⟨i,mem_erase.mpr ⟨ne,mem_univ _⟩⟩
  exact cheap j (hard.restrict (V := V j) fun a => le_sup (f := fun i => V i a) (mem_univ j))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
