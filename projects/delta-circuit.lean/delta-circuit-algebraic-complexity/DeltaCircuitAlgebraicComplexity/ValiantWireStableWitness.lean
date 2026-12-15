import DeltaCircuitAlgebraicComplexity.ValiantWireRobust

/-! Pay for restrictions once per possible original cut, independently of
the number of products. A single restricted subtotal survives every test. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K E J D I : Type} [Field K] [Fintype E] [Fintype J] [Fintype D] [Fintype I]
  {m b v w L p : ℕ}

abbrev WideType (E : Type) [Fintype E] (m : ℕ) := {a : Ends E Bool // m ≤ crossings a}

def cutTypes (E : Type) [Fintype E] (m : ℕ) := Fintype.card (WideType E m)

/-- A single table on the outer alphabet. Each inner alphabet may be
selected independently on every wire, using the same injection at both ends. -/
def Stable (K J D : Type) [Field K] [Fintype J] [Fintype D]
    (time : J → ℕ) (m b v L p : ℕ) : Prop :=
  ∃ (n : ℕ) (_ : v ≤ n) (a : Ends (J × D) Bool)
    (F : Ends (J × D) (Fin (n * L)) → K),
    m ≤ crossings a ∧ cutRank a F ≤ b ∧
    ∀ g : Box.Map (J × D) n (n * L), ∀ r j s B, ReadAt time r j s B →
      cutRank a F * v ^ p < cutRank r (Box.pull g F)

theorem stable_of_groups (time : J → ℕ) (pos : 0 < v) (grow : 0 < L)
    (a : I → Ends (J × D) Bool) (F : I → Ends (J × D) (Fin w) → K)
    (wide : ∀ i, m ≤ crossings (a i)) (eq : ∀ z, agree K z = ∑ i, F i z)
    (cap : (∑ i, cutRank (a i) (F i)) ≤ b)
    (small : b * v ^ p < v ^ Fintype.card D)
    (room : v * L ^ Fintype.card I ≤ w) :
    Stable K J D time m b v L p := by
  have budget : ∑ i, cutRank (a i) (F i) * v ^ p < v ^ Fintype.card D := by
    rw [← sum_mul]
    exact (Nat.mul_le_mul_right _ cap).trans_lt small
  obtain ⟨i,k,_,e,high⟩ := Box.robust time F eq _ pos budget room
  have bound : cutRank (a i) (F i) ≤ b :=
    (single_le_sum (f := fun i => cutRank (a i) (F i)) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans cap
  have move (q : ℕ) (hq : q = v * L ^ k * L) (u : Box.Map (J × D) q w)
      (h : ∀ g : Box.Map (J × D) (v * L ^ k) q, ∀ r j s B, ReadAt time r j s B →
        cutRank (a i) (F i) * v ^ p < cutRank r (Box.pull g (Box.pull u (F i)))) :
      Stable K J D time m b v L p := by
    subst q
    refine ⟨v * L ^ k,Nat.le_mul_of_pos_right _ (pow_pos grow _),a i,
      Box.pull u (F i),wide i,(Box.monotone u _ _).trans bound,?_⟩
    intro g r j s B read
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Box.monotone u (a i) (F i)))
      (h g r j s B read)
  exact move _ (by rw [pow_succ,mul_assoc]) e high

theorem WireSum.counted (h : WireSum K E m w b) :
    ∃ (H : Type) (_ : Fintype H) (a : H → Ends E Bool)
      (F : H → Ends E (Fin w) → K), Fintype.card H = cutTypes E m ∧
      (∀ j, m ≤ crossings (a j)) ∧ (∀ z, agree K z = ∑ j, F j z) ∧
      (∑ j, cutRank (a j) (F j)) ≤ b := by
  obtain ⟨I,fi,c,G,r,wide,low,eq,cost⟩ := h
  let T := WideType E m
  let g : I → T := fun i => ⟨c i,wide i⟩
  obtain ⟨sum,le⟩ := group_ranks G eq g Subtype.val r low
  exact ⟨T,inferInstance,Subtype.val,_,rfl,fun j => j.property,sum,le.trans cost⟩

theorem WireSum.stable (h : WireSum K (J × D) m w b) (time : J → ℕ)
    (pos : 0 < v) (grow : 0 < L)
    (small : b * v ^ p < v ^ Fintype.card D)
    (room : v * L ^ cutTypes (J × D) m ≤ w) :
    Stable K J D time m b v L p := by
  obtain ⟨H,fh,a,F,size,wide,eq,cap⟩ := h.counted
  exact stable_of_groups time pos grow a F wide eq cap small (by rw [size]; exact room)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
