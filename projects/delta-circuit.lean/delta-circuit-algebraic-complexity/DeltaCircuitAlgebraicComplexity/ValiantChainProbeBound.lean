import DeltaCircuitAlgebraicComplexity.ValiantProbeLayer
import DeltaCircuitAlgebraicComplexity.ValiantProbeCeiling
import DeltaCircuitAlgebraicComplexity.ValiantChainQuartic

/-! The order of growth of the disjoint first-order score on the complete
matrix chain is quartic, even with arbitrary entries, probe points and
directions. This bounds the test itself, not the size of a smallest formula. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.ProbeBound
open ProbeSpace MvPolynomial Module Submodule Finset
open scoped Classical

variable {K I J Q D G : Type} [Field K] [Fintype I] [Fintype J]
  [Fintype Q] [DecidableEq Q]

def work (cost : Var D Q → ℕ) : List D → ℕ
  | [] => 0
  | i::l => work cost l + ∑ z, cost (i,z)

theorem cover (u : Var D Q → Profile K I J) (fixed : ∀ z, ∃ v, ∀ i, (u z i).snd = v)
    (cost : Var D Q → ℕ) (free : ∀ z, cost z = 0 → Flat (u z)) (l : List D) (a : Q) :
    ∃ A : Space K I, ∃ H : Space K J, (∀ b, Covered A H (aeval u (entry K l a b))) ∧
      finrank K A ≤ 2 * Fintype.card Q ∧
      weight Q A H ≤ 2 * Fintype.card Q + 4 * Fintype.card Q * work cost l := by
  induction l with
  | nil =>
    let A := K ∙ (1 : I → K)
    have le : finrank K A ≤ 1 := line_dim _
    have pos := Fintype.card_pos_iff.mpr (show Nonempty Q from ⟨a⟩)
    refine ⟨A,⊥,fun b => ?_,by omega,?_⟩
    · rw [entry]
      split
      · rw [map_one]
        exact Covered.saved (mem_span_singleton_self _) (fun _ => zero_mem _)
      · rw [map_zero]
        exact Covered.saved (zero_mem _) (fun _ => zero_mem _)
    · simp only [weight,finrank_bot,zero_add,work,mul_zero,add_zero]
      simpa only [mul_one] using Nat.mul_le_mul_left (2 * Fintype.card Q) le
  | cons i l ih =>
    obtain ⟨A,H,c,cap,old⟩ := ih
    obtain ⟨B,L,h,k,le⟩ := layer c cap (fun z => u (i,z)) (fun z => fixed (i,z))
      (fun z => cost (i,z)) (fun z => free (i,z))
    refine ⟨B,L,fun b => ?_,k,?_⟩
    · simp only [entry,map_sum,map_mul,aeval_X]
      exact h b
    · rw [work,mul_add,← add_assoc]
      exact le.trans (Nat.add_le_add_right old _)

theorem one_group (u : Var D Q → Profile K I J) (fixed : ∀ z, ∃ v, ∀ i, (u z i).snd = v)
    (cost : Var D Q → ℕ) (free : ∀ z, cost z = 0 → Flat (u z)) (l : List D) (a b : Q) :
    charge (aeval u (entry K l a b)) ≤
      4 * Fintype.card Q + 4 * Fintype.card Q * work cost l := by
  obtain ⟨A,H,c,_,le⟩ := cover u fixed cost free l a
  have pos := Fintype.card_pos_iff.mpr (show Nonempty Q from ⟨a⟩)
  have t := Nat.le_mul_of_pos_left (finrank K A) (show 0 < 2*Fintype.card Q by omega)
  unfold weight at le
  exact (c b).out.trans (by omega)

variable [Fintype G]

def bill (owner : Var D Q → G) (g : G) (z : Var D Q) : ℕ :=
  if g = owner z then 1 else 0

omit [DecidableEq Q] in
theorem work_sum (owner : Var D Q → G) (l : List D) :
    ∑ g, work (bill owner g) l = l.length * (Fintype.card Q * Fintype.card Q) := by
  induction l with
  | nil => simp [work]
  | cons i l ih =>
    simp only [work,sum_add_distrib,ih,List.length_cons,Nat.succ_mul]
    congr 1
    rw [sum_comm]
    simp [bill]

theorem total [Fintype D] {u : G → Var D Q → Profile K I J} (sel : Selects u)
    (l : List D) (a b : Q) :
    score u (entry K l a b) ≤ 4 * Fintype.card Q *
      (Fintype.card (Var D Q) + l.length * (Fintype.card Q * Fintype.card Q)) := by
  choose owner localJet other using sel
  have fixed (g : G) (z : Var D Q) : ∃ v, ∀ i, (u g z i).snd = v := by
    by_cases h : g = owner z
    · subst g
      exact localJet z
    obtain ⟨v,hv⟩ := other z g h
    exact ⟨v.snd,fun i => by rw [hv]⟩
  have free (g : G) (z : Var D Q) (h : bill owner g z = 0) : Flat (u g z) := by
    apply other z g
    intro eq
    simp [bill,eq] at h
  let S := univ.image owner
  have count : S.card ≤ Fintype.card (Var D Q) := card_image_le.trans card_univ.le
  have spent : ∑ g ∈ S, work (bill owner g) l ≤ l.length * (Fintype.card Q * Fintype.card Q) :=
    (sum_le_sum_of_subset (subset_univ S)).trans_eq (work_sum owner l)
  unfold score
  rw [← sum_subset (subset_univ S) (by
    intro g _ out
    have miss (z : Var D Q) : g ≠ owner z := fun eq => out (mem_image.mpr ⟨z,mem_univ _,eq.symm⟩)
    exact (flat_eval _ (fun z => other z g (miss z)) _).free)]
  apply le_trans (sum_le_sum (s := S) (fun g _ =>
    one_group (u g) (fixed g) (bill owner g) (free g) l a b))
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm S.card,← mul_sum,← mul_add]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add count spent)

theorem quartic {n : ℕ} {u : G → Vars n → Profile K I J} (sel : Selects u) :
    score u (squareEntry K n) ≤ 8*(n+2)*(n+1)^3 := by
  apply (total sel (slots n) 0 0).trans
  simp only [Var,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,slots,
    List.length_append,List.length_ofFn,List.length_singleton]
  exact le_of_eq (by ring)

/-- The explicit probes reach quartic growth, up to an absolute factor. -/
theorem attained (K : Type) [Field K] {n d : ℕ} (pos : 0 < d) (room : 2*d+1 ≤ n) :
    Selects (Quartic.input K (n := n) (d := d)) ∧
    score (Quartic.input K (d := d)) (squareEntry K n) = d*(n+1)^3 := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨Quartic.selects K pos,?_⟩
  have single (g : Quartic.Bank n d) :
      charge (aeval (Quartic.input K g) (squareEntry K n)) =
        Fintype.card (Quartic.PairAt n) := by
    apply charge_diagonal
    intro z
    rw [Quartic.read K room]
    rfl
  simp only [score,single,sum_const,card_univ,smul_eq_mul,Quartic.Bank,Quartic.PairAt,
    Quartic.State,Fintype.card_prod,Fintype.card_fin]
  ring

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.ProbeBound
