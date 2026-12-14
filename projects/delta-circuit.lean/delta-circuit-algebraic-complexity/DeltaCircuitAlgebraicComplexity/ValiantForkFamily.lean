import DeltaCircuitAlgebraicComplexity.ValiantForkCircuit

/-! Uniform resource bounds for nonuniform tree shapes. A complete
binary tree of height floor(log₂(n+1)) is one concrete VP family. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Fork
open MvPolynomial LowDegree

def family (K : Type) [Field K] (t : ℕ → Shape) : Family K where
  vars n := Label (Fin (n+1)) (t n)
  finite _ := inferInstance
  poly n := state (t n) X (0 : Fin (n+1))

theorem size_eq (t : Shape) : size t = 2 * forks t + 1 := by
  induction t with
  | tip => rfl
  | node l r hl hr => rw [size,forks,hl,hr]; omega

theorem family_in_vp (K : Type) [Field K] {t : ℕ → Shape}
    (h : Bounded (fun n => size (t n))) : family K t ∈ VP K := by
  have cap := bounded_mul h (show Bounded (fun n => (n+1)^3) from ⟨1,3,fun n => by simp⟩)
  obtain ⟨a,d,vars⟩ := cap
  obtain ⟨b,e,deg⟩ := h
  obtain ⟨c,f,cost⟩ := bounded_mul
    (show Bounded (fun n => size (t n) * (n+1)^3) from ⟨a,d,vars⟩) (constant 3)
  refine ⟨⟨⟨a,d,fun n => ?_⟩,⟨b,e,fun n => ?_⟩⟩,c,f,fun n => ?_⟩
  · have w := card_label (Fin (n+1)) (t n)
    rw [Fintype.card_fin] at w
    exact w.trans (vars n)
  · exact (homogeneous (t n) X (fun i => isHomogeneous_X K i)
      (0 : Fin (n+1))).totalDegree_le.trans (deg n)
  · apply (circuit K (t n) (0 : Fin (n+1))).weaken
    rw [Fintype.card_fin,← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show forks (t n) ≤ size (t n) by
      rw [size_eq]; omega))).trans (cost n)

def complete : ℕ → Shape
  | 0 => .tip
  | d+1 => .node (complete d) (complete d)

theorem size_complete (d : ℕ) : size (complete d) + 1 = 2^(d+1) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [complete,size,pow_succ]; omega

def balanced (n : ℕ) := complete (Nat.log 2 (n+1))

theorem balanced_bound (n : ℕ) : size (balanced n) + 1 ≤ 2*(n+1) := by
  rw [balanced,size_complete,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

theorem balanced_in_vp (K : Type) [Field K] : family K balanced ∈ VP K := by
  apply family_in_vp
  refine ⟨2,1,fun n => ?_⟩
  rw [pow_one]
  exact (Nat.le_succ _).trans (balanced_bound n)

theorem separation_of_balanced (K : Type) [Field K]
    (h : family K balanced ∉ VBP K) : VBP K ⊂ VP K :=
  ⟨vbp_subset_vp,fun back => h (back (balanced_in_vp K))⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Fork
