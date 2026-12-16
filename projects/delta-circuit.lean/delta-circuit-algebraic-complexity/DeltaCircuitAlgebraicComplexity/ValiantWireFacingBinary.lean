import DeltaCircuitAlgebraicComplexity.ValiantWireFacingBottom

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E : Type} [Field K] [Fintype E] {w : ℕ}

variable {F : Table E K w} {p : Press E K w} {z : Input E w}

def flipped (z : Input E w) (J : Finset E) : Input E w :=
  orient (fun i => decide (i ∈ J)) z

omit [Fintype E] in
theorem flipped_insert (z : Input E w) (J : Finset E) (e : E) (fresh : e ∉ J) :
    flipped z (insert e J) =
      putPair (flipped z J) e ((flipped z J).2 e) ((flipped z J).1 e) := by
  apply Prod.ext <;> funext i <;> by_cases eq : i = e
  all_goals first
    | solve | subst i; simp [flipped,orient,putPair,fresh]
    | solve | simp [flipped,orient,putPair,eq]

/-- Each active position contributes one sign, not a factor two. -/
theorem BottomHit.flip (h : BottomHit F p z) (J : Finset E) (sub : J ⊆ mismatch z) :
    p.run F (flipped z J) = (-1 : K)^J.card * p.run F z := by
  induction J using Finset.induction_on with
  | empty => simp [flipped,orient]
  | @insert e J fresh ih =>
    have same : mismatch (flipped z J) = mismatch z := mismatch_flip _ _
    have he : e ∈ mismatch (flipped z J) := same.symm ▸ sub (mem_insert_self e J)
    have swap := h.skew p (flipped z J) (congrArg Finset.card same).le he ((flipped z J).1 e) ((flipped z J).2 e)
    have id : putPair (flipped z J) e ((flipped z J).1 e) ((flipped z J).2 e) =
        flipped z J := by simp [putPair]
    rw [flipped_insert _ _ _ fresh,swap,id,ih (fun _ hx => sub (mem_insert_of_mem hx)),
      card_insert_of_notMem fresh,pow_succ',mul_assoc,neg_one_mul]

/-- Both endpoint choices are made independently. Equal bit positions
pick the original ordered pair or its reverse. -/
def sampleBits (z : Input E w) (x : Input E 2) : Input E w :=
  (fun e => if x.1 e = 0 then z.1 e else z.2 e,
   fun e => if x.2 e = 0 then z.2 e else z.1 e)

theorem sample_mismatch (z : Input E w) (x : Input E 2) :
    mismatch (sampleBits z x) = (mismatch z).filter fun e => x.1 e = x.2 e := by
  ext e
  have test (y : Input E w) : e ∈ mismatch y ↔ y.1 e ≠ y.2 e :=
    ⟨fun h => (mem_filter.mp h).2,fun ne => mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  rw [mem_filter,test,test]
  simp only [sampleBits]
  generalize x.1 e = a
  generalize x.2 e = b
  fin_cases a <;> fin_cases b <;> simp [ne_comm]

def reversedBits (z : Input E w) (x : Word E 2) :=
  (mismatch z).filter fun e => x e ≠ 0

theorem sample_flip (z : Input E w) (x : Input E 2)
    (ok : ∀ e ∈ mismatch z, x.1 e = x.2 e) :
    sampleBits z x = flipped z (reversedBits z x.1) := by
  have localEq (e : E) (diff : z.1 e ≠ z.2 e) : x.1 e = x.2 e :=
    ok e (mem_filter.mpr ⟨mem_univ _,diff⟩)
  apply Prod.ext <;> funext e <;> by_cases eq : z.1 e = z.2 e
  all_goals first
    | solve | simp [sampleBits,flipped,orient,reversedBits,eq]
    | solve | have same := localEq e eq
              by_cases zero : x.1 e = 0 <;>
                simp [sampleBits,flipped,orient,reversedBits,mismatch,eq,← same,zero]

theorem BottomHit.binary (h : BottomHit F p z) (x : Input E 2) :
    p.run F (sampleBits z x) =
      if ∀ e ∈ mismatch z, x.1 e = x.2 e
      then (-1 : K)^(reversedBits z x.1).card * p.run F z else 0 := by
  split
  · rename_i ok
    rw [sample_flip z x ok]
    exact h.flip (reversedBits z x.1) (filter_subset _ _)
  · rename_i bad
    apply h.below
    rw [sample_mismatch]
    apply card_lt_card
    refine ⟨filter_subset _ _,fun sub => bad (fun e he => ?_)⟩
    exact (mem_filter.mp (sub he)).2

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
