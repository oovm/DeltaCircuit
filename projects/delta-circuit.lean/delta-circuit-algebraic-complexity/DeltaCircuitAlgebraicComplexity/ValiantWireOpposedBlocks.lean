import DeltaCircuitAlgebraicComplexity.ValiantWireBlock

/-! Opposing pairs of blocks defeat every whole-letter orientation.
The isolated block test still costs at least one whole block alphabet. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Opposed
open Finset
open scoped Classical

variable {J D : Type} [Fintype J] [Fintype D] {w : ℕ}

abbrev Pair (J : Type) := {p : J × J // p.1 ≠ p.2}

def cut (p : Pair J) : Ends (J × D) Bool :=
  (fun e => decide (e.1 = p.val.1),fun e => decide (e.1 = p.val.2))

omit [Fintype J] [Fintype D] in
theorem isolated (p : Pair J) : Isolates (cut (D := D) p) p.val.2 true := by
  simp [Isolates,cut,Ne.symm p.property]

theorem width (p : Pair J) : crossings (cut (D := D) p) = 2 * Fintype.card D := by
  unfold crossings
  rw [card_filter,Fintype.sum_prod_type]
  have split (j : J) (e : D) :
      (if (cut p).1 (j,e) ≠ (cut p).2 (j,e) then (1 : ℕ) else 0) =
        (if j = p.val.1 then 1 else 0) + (if j = p.val.2 then 1 else 0) := by
    by_cases h : j = p.val.1
    · subst j
      simp [cut,p.property]
    · simp [cut,h]
  simp_rw [split,sum_add_distrib]
  simp [two_mul]

def weight (S : Finset (J × D)) (s : J × D → Bool) (j : J) : ℤ :=
  ∑ e : D, if (j,e) ∈ S then (if s (j,e) then -1 else 1) else 0

omit [Fintype J] in
theorem weight_bound (S : Finset (J × D)) (s : J × D → Bool) (j : J) :
    |weight S s j| ≤ (Fintype.card D : ℤ) := by
  unfold weight
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (g := fun _ => (1 : ℤ)) ?_).trans_eq (by simp)
  intro e _
  cases h : s (j,e) <;> by_cases a : (j,e) ∈ S <;> simp [a]

theorem same_weight (many : 2 * Fintype.card D + 1 < Fintype.card J)
    (S : Finset (J × D)) (s : J × D → Bool) :
    ∃ p : Pair J, weight S s p.val.1 = weight S s p.val.2 := by
  let f (j : J) : Fin (2 * Fintype.card D + 1) :=
    ⟨(weight S s j + Fintype.card D).toNat,by
      have h := abs_le.mp (weight_bound S s j)
      omega⟩
  have bad : ¬ Function.Injective f := fun inj =>
    (not_lt_of_ge (Fintype.card_le_of_injective f inj)) (by simpa using many)
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨a,b,e,ne⟩ := bad
  refine ⟨⟨(a,b),ne⟩,?_⟩
  have ha := abs_le.mp (weight_bound S s a)
  have hb := abs_le.mp (weight_bound S s b)
  have eq := congrArg Fin.val e
  simp only [f] at eq
  change weight S s a = weight S s b
  omega

theorem score (S : Finset (J × D)) (s : J × D → Bool) (p : Pair J) (b : Bool) :
    (∑ e ∈ S, signAt (orient s (cut p)) b e) =
      (if b then (-1 : ℤ) else 1) * (weight S s p.val.2 - weight S s p.val.1) := by
  have r (j : J) (e : D) :
      (if (j,e) ∈ S then signAt (orient s (cut p)) b (j,e) else 0) =
        (if b then (-1 : ℤ) else 1) *
        ((if j = p.val.2 then (if (j,e) ∈ S then (if s (j,e) then (-1 : ℤ) else 1) else 0) else 0) -
         (if j = p.val.1 then (if (j,e) ∈ S then (if s (j,e) then (-1 : ℤ) else 1) else 0) else 0)) := by
    by_cases t : (j,e) ∈ S
    · simp only [t,↓reduceIte,signAt,orient,cut]
      cases b <;> cases hs : s (j,e) <;>
        by_cases a : j = p.val.1 <;> by_cases d : j = p.val.2 <;>
        simp [a,d,p.property,Ne.symm p.property]
    · simp [t]
  have changeSum : S = univ.filter (fun e => e ∈ S) := by ext; simp
  conv => lhs; arg 1; rw [changeSum]
  rw [sum_filter,Fintype.sum_prod_type]
  simp_rw [r,← mul_sum,sum_sub_distrib]
  simp [weight]

theorem blind (many : 2 * Fintype.card D + 1 < Fintype.card J)
    (S : Finset (J × D)) (s : J × D → Bool) (rev : Pair J → Bool) (w : ℕ) :
    w ^ S.card ≤ ∑ p : Pair J, w ^ leaks S (orient s (cut p)) (rev p) := by
  obtain ⟨p,eq⟩ := same_weight many S s
  have z := sign_sum S (orient s (cut p)) (rev p)
  rw [score,eq,sub_self,mul_zero,zero_add] at z
  have h : leaks S (orient s (cut p)) (rev p) = S.card := by exact_mod_cast z
  refine Eq.trans_le (congrArg (fun n => w^n) h.symm) ?_
  exact single_le_sum (f := fun q => w ^ leaks S (orient s (cut q)) (rev q))
    (fun _ _ => Nat.zero_le _) (mem_univ p)

theorem units (o : Ends (J × D) (Fin w)) (small : Fintype.card (Pair J) < w ^ Fintype.card D) :
    (1 : Equations (Pair J) (J × D) w) ∈ relations cut o :=
  unit_of_blocks (fun p => p.val.2) (fun _ => true) isolated small

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Opposed
