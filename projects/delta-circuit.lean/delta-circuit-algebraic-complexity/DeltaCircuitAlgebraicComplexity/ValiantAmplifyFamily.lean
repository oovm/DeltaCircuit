import DeltaCircuitAlgebraicComplexity.ValiantAmplifyEncoding

/-! Logarithmically many groups give polynomial decoding cost with an unbounded error exponent. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
open MvPolynomial Finset
open scoped Classical

open LowDegree
variable {K : Type} [Field K] {p : Family K} {M : Measure K}

def depth (n : ℕ) := Nat.log 2 (n+1)

abbrev Group (n : ℕ) := Fin (depth n)
abbrev Letter (n : ℕ) := Fin (n+1)

def encoded (p : Family K) : Family K where
  vars n := Input (p.vars n) (Group n) (Letter n)
  finite _ := inferInstance
  poly n := tag (Group n) (Letter n) (p.poly n)

theorem depth_bound : Bounded depth :=
  ⟨1,1,fun n => by simpa [depth] using Nat.log_le_self 2 (n+1)⟩

theorem copies_bound : Bounded (fun n => 2^depth n) :=
  ⟨1,1,fun n => by simpa [depth] using Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)⟩

theorem width_bound : Bounded (fun n => n+1) := ⟨1,1,fun n => by simp⟩

theorem overhead_bound : Bounded (fun n => overhead (depth n) (n+1)) :=
  bounded_add (bounded_mul (constant 2)
    (bounded_mul depth_bound (bounded_add width_bound (constant 1)))) (constant 2)

theorem admissible (h : Admissible p) : Admissible (encoded p) := by
  constructor
  · change Bounded (fun n => Fintype.card (Input (p.vars n) (Group n) (Letter n)))
    simp only [Input,Group,Letter,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact bounded_add h.1 (bounded_mul depth_bound width_bound)
  · obtain ⟨a,d,b⟩ := bounded_add h.2 (bounded_add
      (bounded_mul depth_bound (bounded_add width_bound (constant 1))) (constant 1))
    refine ⟨a,d,fun n => (degree (p.poly n) (Group n) (Letter n)).trans ?_⟩
    simpa [Group,Letter] using b n

theorem Stable.small (h : Stable M) (mul : CanMultiply M) (hp : Small M p) :
    Small M (encoded p) := by
  obtain ⟨a,d,b⟩ := hp
  have base : Bounded (fun n => a*(n+1)^d) := ⟨a,d,fun _ => le_rfl⟩
  obtain ⟨c,e,t⟩ := bounded_add base overhead_bound
  refine ⟨c,e,fun n => h.weaken (h.encode mul (b n) (Group n) (Letter n)) ?_⟩
  simpa [Group,Letter] using t n

theorem encode_vf (hp : p ∈ VF K) : encoded p ∈ VF K :=
  ⟨admissible hp.1,(stable_tree K).small (tree_multiply K) hp.2⟩

theorem encode_vbp (hp : p ∈ VBP K) : encoded p ∈ VBP K :=
  ⟨admissible hp.1,(stable_program K _).small (program_multiply K _) hp.2⟩

theorem encode_vp (hp : p ∈ VP K) : encoded p ∈ VP K :=
  ⟨admissible hp.1,(stable_program K _).small (program_multiply K _) hp.2⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
