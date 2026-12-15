import DeltaCircuitAlgebraicComplexity.ValiantChainQuartic

/-! Record every variable leaf before choosing any experiments. Restricting
the charge to a set of variables leaves the rest of the tree unrestricted. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

variable {σ K I J : Type} [Field K] [Fintype σ] {p : MvPolynomial σ K}
  {s : ℕ} {r : σ → ℕ}

/-- Same atoms and binary gates as Tree. Both copies of a subtree are charged. -/
inductive Ledger : MvPolynomial σ K → ℕ → (σ → ℕ) → Prop where
  | scalar (a : K) : Ledger (C a) 0 0
  | var (x : σ) : Ledger (X x) 0 (fun y => if y = x then 1 else 0)
  | add {p q s t r u} : Ledger p s r → Ledger q t u → Ledger (p+q) (s+t+1) (r+u)
  | sub {p q s t r u} : Ledger p s r → Ledger q t u → Ledger (p-q) (s+t+1) (r+u)
  | mul {p q s t r u} : Ledger p s r → Ledger q t u → Ledger (p*q) (s+t+1) (r+u)

omit [Fintype σ] in
theorem record (h : Tree p s) : ∃ r, Ledger p s r := by
  induction h with
  | leaf a =>
    rcases a with ⟨c,rfl⟩ | ⟨x,rfl⟩
    · exact ⟨_,.scalar c⟩
    · exact ⟨_,.var x⟩
  | add _ _ l r => exact ⟨_,l.choose_spec.add r.choose_spec⟩
  | sub _ _ l r => exact ⟨_,l.choose_spec.sub r.choose_spec⟩
  | mul _ _ l r => exact ⟨_,l.choose_spec.mul r.choose_spec⟩

omit [Fintype σ] in
theorem Ledger.tree (h : Ledger p s r) : Tree p s := by
  induction h with
  | scalar a => exact .leaf (.inl ⟨a,rfl⟩)
  | var x => exact .leaf (.inr ⟨x,rfl⟩)
  | add _ _ l r => exact l.add r
  | sub _ _ l r => exact l.sub r
  | mul _ _ l r => exact l.mul r

theorem Ledger.total (h : Ledger p s r) : ∑ x, r x ≤ s+1 := by
  induction h with
  | scalar => simp
  | var => simp
  | add _ _ l r | sub _ _ l r | mul _ _ l r =>
    simp only [Pi.add_apply,sum_add_distrib]
    omega

variable [Fintype I] [Nonempty I]

omit [Fintype σ] in
theorem Ledger.local_bound (h : Ledger p s r) (u : σ → Profile K I J) (S : Finset σ)
    (fixed : ∀ x, ∃ v, ∀ i, (u x i).snd = v) (outside : ∀ x ∉ S, Flat (u x)) :
    charge (aeval u p) ≤ 2 * ∑ x ∈ S, r x := by
  induction h with
  | scalar a =>
    rw [aeval_C]
    have free : Flat (algebraMap K (Profile K I J) a) :=
      ⟨algebraMap K (Jet K J) a,fun _ => rfl⟩
    rw [free.free]
    exact Nat.zero_le _
  | var x =>
    rw [aeval_X]
    by_cases hx : x ∈ S
    · simpa [hx] using scalar_leaf (u x) (fixed x)
    · rw [(outside x hx).free]; exact Nat.zero_le _
  | add _ _ a b =>
    rw [map_add]
    apply (charge_add _ _).trans
    simp only [Pi.add_apply,sum_add_distrib,mul_add]
    exact Nat.add_le_add a b
  | sub _ _ a b =>
    rw [map_sub]
    apply (charge_sub _ _).trans
    simp only [Pi.add_apply,sum_add_distrib,mul_add]
    exact Nat.add_le_add a b
  | mul _ _ a b =>
    rw [map_mul]
    apply (charge_mul _ _).trans
    simp only [Pi.add_apply,sum_add_distrib,mul_add]
    exact Nat.add_le_add a b

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
