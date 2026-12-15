import DeltaCircuitAlgebraicComplexity.ValiantCrossUniversalGap

/-! Normalize both full target maps while retaining the two shared error spaces. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S]

/-- The two error terms share their outer factors across all tests. -/
structure Residue (K I Q R S : Type) [DecidableEq I] [Field K] [Fintype Q] [DecidableEq Q]
    [Fintype R] [Fintype S] where
  L : I → EndMat Q K
  N : I → EndMat Q K
  Y : I → EndMat Q K
  P : I → Matrix Q R K
  T : I → Matrix R Q K
  U : I → Matrix Q S K
  V : I → Matrix S Q K
  read : ∀ i j, L i * Y j - Y j * N i + (P i * T j + U j * V i) =
    if i = j then 1 else 0

omit [Fintype S] in
theorem split_surjection [DecidableEq R] (A : Matrix Q R K)
    (full : Fintype.card Q ≤ A.rank) :
    ∃ (n : ℕ) (W : Matrix R Q K) (H : Matrix R (Fin n) K) (J : Matrix (Fin n) R K),
      n + Fintype.card Q = Fintype.card R ∧ W * A + H * J = 1 := by
  obtain ⟨W,inv⟩ := right_section A full
  obtain ⟨n,H,J,hn,_,_,fix⟩ := kernel_split A
  have eq : A * (1 - W*A) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,inv,Matrix.one_mul,sub_self]
  refine ⟨n,W,H,J*(1-W*A),by have := rank_le_card_height A; omega,?_⟩
  have h : H*J*(1-W*A) = 1-W*A := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec]
    apply fix
    rw [mulVec_mulVec,eq,zero_mulVec]
  rw [← Matrix.mul_assoc,h]
  abel

/-- Use the same complements for every remaining address. -/
theorem Scheme.residue [DecidableEq I] (X : Scheme K I Q R S) (a : I)
    (left : Fintype.card Q ≤ (X.A a).rank) (right : Fintype.card Q ≤ (X.D a).rank) :
    ∃ n m : ℕ, n + Fintype.card Q = Fintype.card R ∧ m + Fintype.card Q = Fintype.card S ∧
      Nonempty (Residue K {i : I // i ≠ a} Q (Fin n) (Fin m)) := by
  classical
  obtain ⟨n,W,H,J,hn,e⟩ := split_surjection (X.A a) left
  obtain ⟨m,Z,F,G,hm,f⟩ := split_surjection (X.D a)ᵀ (by rwa [rank_transpose])
  have g : X.D a * Zᵀ + Gᵀ * Fᵀ = 1 := by
    simpa only [transpose_add,transpose_mul,transpose_transpose,transpose_one] using
      congrArg Matrix.transpose f
  refine ⟨n,m,hn,hm,⟨⟨fun i => X.A i.val * W,fun i => Zᵀ * X.D i.val,
    fun i => X.A a * X.B i.val,fun i => X.A i.val * H,fun i => J * X.B i.val,
    fun i => X.C i.val * Gᵀ,fun i => Fᵀ * X.D i.val,?_⟩⟩⟩
  intro i j
  have other := eq_neg_of_add_eq_zero_left (X.off a j.val j.property.symm)
  have h : X.A i.val * X.B j.val + X.C j.val * X.D i.val =
      if i = j then 1 else 0 := by
    split
    · subst j; exact X.diag _
    · exact X.off _ _ (fun eq => by exact ‹i ≠ j› (Subtype.ext eq))
  rw [← h]
  have z := congrArg (fun M => X.A i.val * M * X.B j.val) e
  have y := congrArg (fun M => X.C j.val * M * X.D i.val) g
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.mul_assoc] at z y
  rw [← z,← y,other]
  simp only [Matrix.mul_assoc,Matrix.neg_mul,Matrix.mul_neg,sub_neg_eq_add]
  abel

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
