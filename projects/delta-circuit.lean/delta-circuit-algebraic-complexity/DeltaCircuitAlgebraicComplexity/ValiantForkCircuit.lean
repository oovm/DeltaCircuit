import DeltaCircuitAlgebraicComplexity.ValiantForkStates

/-! A single shared circuit computes every root state. Descendants of
a fork remain in the pool while every parent coordinate is formed. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Fork
open MvPolynomial Finset

variable {σ Q K : Type} [Field K] {S : Pool σ K} {b : ℕ}

abbrev Run (S : Pool σ K) (b : ℕ) := Budget.Run (Step .circuit) {p | Atom p} S b

theorem available (run : Run S b) {p} (h : Atom p) : p ∈ S := by
  induction run with
  | initial => exact h
  | extend _ e ih => cases e <;> exact Set.mem_insert_of_mem _ ih

private theorem fold (run : Run S b) (x y : Q → MvPolynomial σ K)
    (hx : ∀ i, x i ∈ S) (hy : ∀ j, y j ∈ S)
    (w : Q × Q × Q → MvPolynomial σ K) (hw : ∀ z, Atom (w z))
    (a : Q) (A : Finset (Q × Q)) :
    ∃ T, Run T (b + A.card * 3) ∧ S ⊆ T ∧
      (∑ z ∈ A, x z.1 * y z.2 * w (a,z)) ∈ T := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [card_empty,Nat.zero_mul,Nat.add_zero,sum_empty]
    exact ⟨S,run,Set.Subset.rfl,available run (.inl ⟨0,by simp⟩)⟩
  | @insert z A hz ih =>
    obtain ⟨T,rt,st,out⟩ := ih
    have u := rt.extend (Step.mul (st (hx z.1)) (st (hy z.2)) (.inl rfl))
    have v := u.extend (Step.mul (Set.mem_insert ..) (available u (hw (a,z))) (.inl rfl))
    have e := v.extend (Step.add (Set.mem_insert ..)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ out)))
    rw [sum_insert hz,card_insert_of_notMem hz,Nat.succ_mul,← Nat.add_assoc]
    exact ⟨_,e,((st.trans (Set.subset_insert ..)).trans (Set.subset_insert ..)).trans
      (Set.subset_insert ..),Set.mem_insert ..⟩

variable [Fintype Q]

private theorem rows (run : Run S b) (x y : Q → MvPolynomial σ K)
    (hx : ∀ i, x i ∈ S) (hy : ∀ j, y j ∈ S)
    (w : Q × Q × Q → MvPolynomial σ K) (hw : ∀ z, Atom (w z)) (B : Finset Q) :
    ∃ T, Run T (b + B.card * (Fintype.card (Q × Q) * 3)) ∧ S ⊆ T ∧
      ∀ a ∈ B, join x y w a ∈ T := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨S,by simpa using run,Set.Subset.rfl,by simp⟩
  | @insert a B ha ih =>
    obtain ⟨T,rt,st,out⟩ := ih
    obtain ⟨U,ru,tu,z⟩ := fold rt x y (fun i => st (hx i)) (fun j => st (hy j)) w hw a univ
    rw [card_insert_of_notMem ha,Nat.succ_mul,← Nat.add_assoc]
    refine ⟨U,ru,st.trans tu,fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl|h
    · exact z
    · exact tu (out i h)

def forks : Shape → ℕ
  | .tip => 0
  | .node l r => forks l + forks r + 1

theorem execute (t : Shape) (w : Label Q t → MvPolynomial σ K)
    (hw : ∀ i, Atom (w i)) (run : Run S b) :
    ∃ T, Run T (b + forks t * (Fintype.card Q ^ 3 * 3)) ∧ S ⊆ T ∧ ∀ a, state t w a ∈ T := by
  induction t generalizing S b with
  | tip => exact ⟨S,by simpa [forks] using run,Set.Subset.rfl,fun a => available run (hw a)⟩
  | node l r hl hr =>
    obtain ⟨T,rt,st,hx⟩ := hl (fun i => w (.inr (.inl i))) (fun _ => hw _) run
    obtain ⟨U,ru,tu,hy⟩ := hr (fun i => w (.inr (.inr i))) (fun _ => hw _) rt
    obtain ⟨V,rv,uv,h⟩ := rows ru _ _ (fun i => tu (hx i)) hy
      (fun i => w (.inl i)) (fun _ => hw _) univ
    rw [card_univ,Fintype.card_prod,← pow_two,← mul_assoc (Fintype.card Q),← pow_succ'] at rv
    rw [forks,Nat.succ_mul,Nat.add_mul,← Nat.add_assoc,← Nat.add_assoc]
    exact ⟨V,rv,(st.trans tu).trans uv,fun a => h a (mem_univ _)⟩

theorem circuit (K : Type) [Field K] (t : Shape) (a : Q) :
    Computes .circuit (state t X a : MvPolynomial (Label Q t) K)
      (forks t * (Fintype.card Q ^ 3 * 3)) := by
  obtain ⟨T,run,_,out⟩ := execute t (X : Label Q t → MvPolynomial (Label Q t) K)
    (fun i => .inr ⟨_,rfl⟩) .initial
  exact ⟨T,_,run,out a,by simp⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Fork
