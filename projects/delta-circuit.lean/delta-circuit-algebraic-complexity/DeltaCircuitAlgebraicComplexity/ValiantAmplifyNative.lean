import DeltaCircuitAlgebraicComplexity.ValiantAmplifyChain

/-! Keep the entire unprojected product of independent matrices as the actual target. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
open MvPolynomial Finset
open scoped Classical

open Chain
variable {K : Type} [Field K] {n s : ℕ}

abbrev Point (n : ℕ) := Fin (order n+1)
abbrev Level (n : ℕ) := Slot (Option (Point n)) (Group n)

def levels (n : ℕ) : List (Level n) :=
  pairs (Option (Point n)) (univ : Finset (Group n)).toList ++ (slots (order n)).map Sum.inl

def chain (K : Type) [Field K] : Family K where
  vars n := Var (Level n) (Point n)
  finite _ := inferInstance
  poly n := entry K (levels n) 0 0

theorem length_pairs {I : Type} (J : Type) (l : List I) :
    (pairs J l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [show pairs J (i::l) = .inr (i,true) :: .inr (i,false) :: pairs J l from rfl]
    simp only [List.length_cons,ih]
    omega

theorem length_levels (n : ℕ) :
    (levels n).length = 2*depth n + (order n+1+1) := by
  simp [levels,length_pairs,Group,slots]

theorem level_bound (n : ℕ) : (levels n).length ≤ 4*(order n+1) := by
  rw [length_levels,width]
  have h : depth n ≤ n+1 := Nat.log_le_self ..
  have g : n+1 ≤ (n+1)^2 := Nat.le_self_pow (by decide) _
  omega

theorem levels_all (n : ℕ) : Fintype.card (Level n) = (levels n).length := by
  simp only [Level,Slot,Point,Group,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,Fintype.card_option,length_levels]
  omega

theorem chain_branch (K : Type) [Field K] :
    chain K ∈ AtScale (Computes .branch) (fun n => (n+1)^6) := by
  refine ⟨⟨⟨4,6,fun n => ?_⟩,⟨4,2,fun n => ?_⟩⟩,28,fun n => ?_⟩
  · change Fintype.card (Var (Level n) (Point n)) ≤ _
    simp only [Var,Fintype.card_prod,levels_all,Point,Fintype.card_fin]
    apply le_trans (Nat.mul_le_mul_right _ (level_bound n))
    rw [width]
    exact le_of_eq (by ring)
  · apply (homogeneous K (levels n) (0 : Point n) 0).totalDegree_le.trans
    simpa only [width] using level_bound n
  · apply (branch K (levels n) (0 : Point n) 0).weaken
    apply le_trans (Nat.mul_le_mul_right _ (level_bound n))
    simp only [Point,Fintype.card_fin,width]
    exact le_of_eq (by ring)

theorem chain_decode {q : MvPolynomial ((chain K).vars n) K}
    (small : Formula q s)
    (few : (q - (chain K).poly n).support.card < ((n+1)^2)^depth n) :
    Formula (squareEntry K (order n)) (2^depth n*(s+1)) := by
  obtain ⟨run,le⟩ := (stable_tree K).pull (p := (chain K).poly n)
    (wire_simple (J := Option (Point n)) (I := Group n) (Q := Point n) K) small
  have eq : bind₁ (wire K) ((chain K).poly n) =
      tag (Group n) (Point n) (squareEntry K (order n)) :=
    wire_tag K (Group n) (slots (order n)) (0 : Point n)
  rw [eq] at le
  have bound := (filtered_size _).trans_lt (le.trans_lt few)
  have counts : Fintype.card (Point n) ^ Fintype.card (Group n) = ((n+1)^2)^depth n := by
    simp [Point,Group,width]
  rw [← counts] at bound
  have h := (stable_tree K).decode run bound
  simpa only [Group,Fintype.card_fin] using h

end DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
