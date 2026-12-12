import DeltaCircuitAlgebraicComplexity.ValiantFamily
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.MvPolynomial.CommRing

/-! A path state sum with three parallel transitions between successive
states. The first transition consists of two edges in series. The remaining
two edges carry opposite signs. All edge variables are independent. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Path
open MvPolynomial

variable {K σ I : Type} [Field K]

abbrev Edge (I : Type) := I × I × Fin 4
abbrev Labels (I : Type) (d : ℕ) := Fin d × Edge I

def term (x : MvPolynomial σ K) (w : Fin 4 → MvPolynomial σ K) :=
  x * w 0 * w 1 + x * w 2 - x * w 3

def advance [Fintype I] (v : I → MvPolynomial σ K) (e : Edge I → MvPolynomial σ K)
    (j : I) := ∑ i, term (v i) (fun a => e (i,j,a))

/-- Layer zero is nearest the output. All initial coordinates equal one. -/
def states [Fintype I] : (d : ℕ) → (Labels I d → MvPolynomial σ K) → I → MvPolynomial σ K
  | 0, _ => fun _ => 1
  | d+1, u => advance (states d (fun z => u (z.1.succ, z.2))) (fun e => u (0,e))

theorem project_states [Fintype I] (d : ℕ) (u : Labels I d → MvPolynomial σ K)
    {τ : Type} (f : σ → MvPolynomial τ K) (j : I) :
    bind₁ f (states d u j) = states d (fun z => bind₁ f (u z)) j := by
  induction d generalizing j with
  | zero => simp [states]
  | succ d ih => simp only [states, advance, term, map_sum, map_add, map_sub, map_mul, ih]

theorem degree_states [Fintype I] (d : ℕ) (u : Labels I d → MvPolynomial σ K)
    (hu : ∀ z, (u z).totalDegree ≤ 1) (j : I) : (states d u j).totalDegree ≤ 2*d := by
  induction d generalizing j with
  | zero => simp [states]
  | succ d ih =>
    apply totalDegree_finsetSum_le
    intro i _
    have old := ih (fun z => u (z.1.succ, z.2)) (fun _ => hu _) i
    have bound (a : Fin 4) :
        (states d (fun z => u (z.1.succ, z.2)) i * u (0,i,j,a)).totalDegree ≤ 2*d+1 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add old (hu _))
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_add _ _).trans
      apply max_le
      · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (bound 0) (hu _)).trans (by omega))
      · exact (bound 2).trans (by omega)
    · exact (bound 3).trans (by omega)

abbrev Run (S : Pool σ K) (b : ℕ) := Budget.Run (Step .branch) {q | Atom q} S b

theorem available {S : Pool σ K} {b} (run : Run S b) {x} (h : Atom x) : x ∈ S := by
  induction run with
  | initial => exact h
  | extend _ e ih => cases e <;> exact Set.mem_insert_of_mem _ ih

private theorem addTerm {S : Pool σ K} {b} (run : Run S b) {x y} (hx : x ∈ S) (hy : y ∈ S)
    (w : Fin 4 → MvPolynomial σ K) (hw : ∀ a, Atom (w a)) :
    ∃ T, Run T (b+7) ∧ S ⊆ T ∧ term x w + y ∈ T := by
  have r₁ := run.extend (Step.mul hx (available run (hw 0)) (.inr (hw 0)))
  have r₂ := r₁.extend (Step.mul (Set.mem_insert ..) (available r₁ (hw 1)) (.inr (hw 1)))
  have h₂ := Set.subset_insert (x * w 0) S |>.trans (Set.subset_insert (x * w 0 * w 1) _)
  have r₃ := r₂.extend (Step.mul (h₂ hx) (available r₂ (hw 2)) (.inr (hw 2)))
  have r₄ := r₃.extend (Step.add (Set.mem_insert_of_mem _ (Set.mem_insert ..)) (Set.mem_insert ..))
  have inside : S ⊆ insert (x*w 0*w 1 + x*w 2)
      (insert (x*w 2) (insert (x*w 0*w 1) (insert (x*w 0) S))) :=
    (h₂.trans (Set.subset_insert ..)).trans (Set.subset_insert ..)
  have r₅ := r₄.extend (Step.mul (inside hx) (available r₄ (hw 3)) (.inr (hw 3)))
  have r₆ := r₅.extend (Step.sub (Set.mem_insert_of_mem _ (Set.mem_insert ..)) (Set.mem_insert ..))
  have inc := (inside.trans (Set.subset_insert (x*w 3) _)).trans (Set.subset_insert (term x w) _)
  exact ⟨_, r₆.extend (.add (Set.mem_insert ..) (inc hy)),
    inc.trans (Set.subset_insert ..), Set.mem_insert ..⟩

private theorem column {S : Pool σ K} {b} (run : Run S b)
    (v : I → MvPolynomial σ K) (hv : ∀ i, v i ∈ S)
    (e : Edge I → MvPolynomial σ K) (he : ∀ z, Atom (e z)) (j : I) (A : Finset I) :
    ∃ T, Run T (b + A.card * 7) ∧ S ⊆ T ∧
      (∑ i ∈ A, term (v i) (fun a => e (i,j,a))) ∈ T := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.zero_mul, Nat.add_zero, Finset.sum_empty]
    exact ⟨S, run, Set.Subset.rfl, available run (.inl ⟨0, by simp⟩)⟩
  | @insert i A hi ih =>
    obtain ⟨T, rt, st, out⟩ := ih
    obtain ⟨U, ru, tu, y⟩ := addTerm rt (st (hv i)) out (fun a => e (i,j,a)) (fun _ => he _)
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, ← Nat.add_assoc]
    exact ⟨_, ru, st.trans tu, y⟩

theorem layer [Fintype I] {S : Pool σ K} {b} (run : Run S b)
    (v : I → MvPolynomial σ K) (hv : ∀ i, v i ∈ S)
    (e : Edge I → MvPolynomial σ K) (he : ∀ z, Atom (e z)) (B : Finset I) :
    ∃ T, Run T (b + B.card * (Fintype.card I * 7)) ∧ S ⊆ T ∧
      ∀ j ∈ B, advance v e j ∈ T := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨S, by simpa using run, Set.Subset.rfl, by simp⟩
  | @insert j B hj ih =>
    obtain ⟨T, rt, st, out⟩ := ih
    obtain ⟨U, ru, tu, y⟩ := column rt v (fun i => st (hv i)) e he j Finset.univ
    rw [Finset.card_insert_of_notMem hj, Nat.succ_mul, ← Nat.add_assoc]
    refine ⟨_, ru, st.trans tu, fun l hl => ?_⟩
    rcases Finset.mem_insert.mp hl with rfl | h
    · exact y
    · exact tu (out _ h)

theorem run_states [Fintype I] (d : ℕ) (u : Labels I d → MvPolynomial σ K)
    (hu : ∀ z, Atom (u z)) :
    ∃ S, Run S (d * (Fintype.card I * (Fintype.card I * 7))) ∧ ∀ j, states d u j ∈ S := by
  induction d with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨_, .initial, fun _ => Or.inl ⟨1, by simp [states]⟩⟩
  | succ d ih =>
    obtain ⟨_, run, out⟩ := ih (fun z => u (z.1.succ, z.2)) (fun _ => hu _)
    obtain ⟨T, rt, _, y⟩ := layer run _ out (fun e => u (0,e)) (fun _ => hu _) Finset.univ
    rw [Nat.succ_mul]
    exact ⟨T, rt, fun j => y j (Finset.mem_univ _)⟩

abbrev Vars (n : ℕ) := Labels (Fin (n+1)) (n+1)

def universal (K : Type) [Field K] (n : ℕ) : MvPolynomial (Vars n) K :=
  states (I := Fin (n+1)) (n+1) X 0

def family (K : Type) [Field K] : Family K where
  vars := Vars
  finite _ := inferInstance
  poly := universal K

theorem family_in_vbp (K : Type) [Field K] : family K ∈ VBP K := by
  refine ⟨⟨⟨4,3, fun n => ?_⟩, ⟨2,1, fun n => ?_⟩⟩, 7,3, fun n => ?_⟩
  · change Fintype.card (Vars n) ≤ _
    simp only [Vars, Labels, Edge, Fintype.card_prod, Fintype.card_fin, pow_succ, pow_zero, Nat.one_mul]
    exact le_of_eq (by ac_rfl)
  · rw [pow_one]
    exact degree_states (I := Fin (n+1)) (n+1) X (fun _ => (totalDegree_X _).le) 0
  · obtain ⟨S, run, out⟩ := run_states (I := Fin (n+1)) (K := K) (n+1) X
      (fun i => .inr ⟨i, rfl⟩)
    refine ⟨_, _, run, out 0, ?_⟩
    simp only [Fintype.card_fin, pow_succ, pow_zero, Nat.one_mul]
    exact le_of_eq (by ac_rfl)

end DeltaCircuit.AlgebraicComplexity.Valiant.Path
