import DeltaCircuitAlgebraicComplexity.ValiantSweepWrongBound

/-! Approximations to different products may edit unrelated diagonal
entries. All off-diagonal values still come from one common table. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K J : Type} [Field K] [Fintype Q] [Fintype J] {a b : Q}
  {d m n l : ℕ} {g : J → Ports Q d → K} {c : Side}

def changed (f h : Ports Q d → K) :=
  univ.filter fun x => f (line x) ≠ h (line x)

def Resists (f : Ports Q d → K) (c : Side) (n B : ℕ) : Prop :=
  ∀ h : Ports Q d → K, (∀ z, Off z → h z = f z) → (changed f h).card ≤ B → Expensive h c n

theorem completion_bound (f : Ports Q d → K) (h : J → Ports Q d → K)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (root : c 0 = true) (large : m ≤ (boundary c d).card)
    (off : ∀ j z, Off z → h j z = (f * g j) z)
    (edits : ∀ j, (changed (f * g j) (h j)).card ≤ l * Fintype.card Q ^ (d-m))
    {r : J → ℕ} (cost : ∀ j, Separated (fun x y => h j (join c x y)) (r j))
    (cap : ∀ j, r j ≤ n) :
    (live line f).card ≤ Fintype.card J * (n+l) * Fintype.card Q ^ (d-m) := by
  let A := fun j => changed (f * g j) (h j)
  have total (z) : ∑ j, (f * g j) z = f z * (if z.1 = z.2 then 1 else 0) := by
    simp only [Pi.mul_apply,← mul_sum,← eq,diagonal_input]
  have zero (z) (bad : Off z) : subtotal h univ z = 0 := by
    rw [subtotal,sum_congr rfl (fun j _ => off j z bad),total,ite_eq_right bad,mul_zero]
  have sub : live line f ⊆ live line (subtotal h univ) ∪ univ.biUnion A := by
    intro x hx
    by_cases miss : x ∈ univ.biUnion A
    · exact mem_union_right _ miss
    have same (j : J) (_ : j ∈ univ) : h j (line x) = (f * g j) (line x) := by
      by_contra ne
      exact miss (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,Ne.symm ne⟩⟩)
    apply mem_union_left
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [subtotal,sum_congr rfl same,total,ite_eq_left (show (line x).1 = (line x).2 from rfl),mul_one]
    exact (mem_filter.mp hx).2
  have bound := isolated univ h (fun _ => c) (fun _ => root) (by
    intro i _ j _ _ cross
    obtain ⟨_,_,u,v⟩ := cross false true
    exact Bool.false_ne_true (u.symm.trans v)) cost (fun _ => large) a zero
  have sum := sum_le_card_nsmul univ r n (fun j _ => cap j)
  rw [card_univ,smul_eq_mul] at sum
  have err := card_biUnion_le_card_mul univ A _ (fun j _ => edits j)
  rw [card_univ,← mul_assoc] at err
  rw [mul_add,add_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (bound.trans (Nat.mul_le_mul_right _ sum)) err))

theorem resistant_overlap
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (hd : m ≤ d) (few : Fintype.card J ^ 2 * (n+l) < Fintype.card Q ^ m) :
    ∃ i, ∀ c : Side, c 0 = true → m ≤ (boundary c d).card →
      ∃ j, Resists (g i * g j) c n (l * Fintype.card Q ^ (d-m)) := by
  obtain ⟨i,rich⟩ := broad_term eq hd few
  refine ⟨i,fun c root large => ?_⟩
  by_contra! bad
  unfold Resists Expensive at bad
  push Not at bad
  choose h off edits r cost cap using bad
  exact rich.not_ge (completion_bound (g i) h eq root large off edits cost cap)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
