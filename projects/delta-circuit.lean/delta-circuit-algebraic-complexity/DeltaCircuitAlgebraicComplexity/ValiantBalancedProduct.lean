import DeltaCircuitAlgebraicComplexity.ValiantChainComplete

/-!
Splitting a chain in half duplicates subtrees for each intermediate
state. A leaf count charges for the copies without padding the sums.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain
open MvPolynomial Finset

variable {I Q K σ : Type} [Field K] [Fintype Q] [DecidableEq Q]

theorem entry_append (K : Type) [Field K] (l r : List I) (a b : Q) :
    entry K (l ++ r) a b = ∑ j, entry K r a j * entry K l j b := by
  induction l generalizing b with
  | nil => simp [entry]
  | cons i l ih =>
    rw [List.cons_append, entry]
    simp_rw [ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [entry, Finset.mul_sum]
    simp only [mul_assoc]

def Leaves (p : MvPolynomial σ K) (N : ℕ) : Prop := ∃ s, Tree p s ∧ s+1 ≤ N

theorem Leaves.sum {A : Type} (B : Finset A) (ne : B.Nonempty)
    (f : A → MvPolynomial σ K) {N : ℕ} (ok : ∀ i ∈ B, Leaves (f i) N) :
    Leaves (∑ i ∈ B, f i) (B.card*N) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp at ne
  | @insert i B hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul]
    have head := ok i (mem_insert_self i B)
    rcases B.eq_empty_or_nonempty with rfl | h
    · simpa using head
    obtain ⟨s,a,ha⟩ := head
    obtain ⟨t,b,hb⟩ := ih h (fun j hj => ok j (mem_insert_of_mem hj))
    exact ⟨_, a.add b, by omega⟩

theorem balanced (K : Type) [Field K] (l : List I) (a b : Q) (t : ℕ)
    (h : l.length ≤ 2^t) : Leaves (entry K l a b) ((2*Fintype.card Q)^t) := by
  induction t generalizing l a b with
  | zero =>
    rw [pow_zero] at h ⊢
    match l with
    | [] =>
      rw [entry]
      split
      · exact ⟨_, .leaf (.inl ⟨1, by simp⟩), le_rfl⟩
      · exact ⟨_, .leaf (.inl ⟨0, by simp⟩), le_rfl⟩
    | [i] =>
      have e : entry K [i] a b = X (i,a,b) := by simp [entry]
      exact ⟨_, .leaf (.inr ⟨_,e⟩), le_rfl⟩
    | _::_::_ => simp at h
  | succ t ih =>
    let _ : Nonempty Q := ⟨a⟩
    rw [pow_succ] at h
    let u := l.take (2^t)
    let v := l.drop (2^t)
    have hu : u.length ≤ 2^t := by simp [u]
    have hv : v.length ≤ 2^t := by simp only [v,List.length_drop]; omega
    have eq := entry_append K u v a b
    rw [show u ++ v = l from List.take_append_drop ..] at eq
    rw [eq, pow_succ, show (2*Fintype.card Q)^t * (2*Fintype.card Q) =
      (univ : Finset Q).card * (2*(2*Fintype.card Q)^t) by rw [card_univ]; ring]
    apply Leaves.sum _ univ_nonempty
    intro j _
    obtain ⟨_,left,hleft⟩ := ih v a j hv
    obtain ⟨_,right,hright⟩ := ih u j b hu
    exact ⟨_,left.mul right,by omega⟩

theorem width_two (K : Type) [Field K] (l : List I) (a b : Fin 2) :
    Formula (entry K l a b) (4*(l.length+1)^2) := by
  obtain ⟨j,tr,h⟩ := balanced K l a b (Nat.log 2 (l.length+1) + 1)
    (le_trans (Nat.le_succ _) (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le)
  rw [Fintype.card_fin, pow_succ', ← pow_two, ← pow_mul, mul_comm 2 (Nat.log _ _),
    pow_mul] at h
  refine ⟨j,tr,(Nat.le_succ j).trans (h.trans ?_)⟩
  exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.pow_log_le_self _ (Nat.succ_ne_zero _)) _)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain
