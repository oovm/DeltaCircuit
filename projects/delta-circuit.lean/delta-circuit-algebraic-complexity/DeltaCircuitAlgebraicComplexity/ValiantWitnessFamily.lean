import DeltaCircuitAlgebraicComplexity.ValiantLocalWitness
import DeltaCircuitAlgebraicComplexity.ValiantHardLayer

/-! A polynomial number of bounded-arity local tables may share an
arbitrary polynomial number of Boolean variables. The sum is over global
assignments, not independent choices for each occurrence. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.LocalWitness
open MvPolynomial Finset LowDegree

variable {V P W : Type} [Fintype V] [Fintype P] [Fintype W]

def verifier (K : Type) [Field K] (w : Wire V P W) := ∏ v, factor K w v

open scoped Classical in
def partition (K : Type) [Field K] (w : Wire V P W) : MvPolynomial (Label V P) K :=
  ∑ e : W → Bool, ∏ v : V, X (v,value e ∘ w v)

theorem verified (K : Type) [Field K] (w : Wire V P W) :
    booleanSum (verifier K w) = partition K w := by
  classical
  unfold booleanSum partition
  apply sum_congr rfl
  intro e _
  change specialize K _ e (verifier K w) = _
  rw [verifier,map_prod]
  simp only [factor_read]

omit [Fintype W] in
theorem cost (K : Type) [Field K] (w : Wire V P W) :
    Formula (verifier K w) (Fintype.card V * (2^Fintype.card P * (Fintype.card P * 2 + 2) + 1)) := by
  simpa only [verifier,card_univ] using Formula.prod univ (factor K w)
    (fun v _ => factor_cost K w v)

omit [Fintype P] in
theorem homogeneous (K : Type) [Field K] (w : Wire V P W) :
    (partition K w).IsHomogeneous (Fintype.card V) := by
  classical
  rw [partition]
  apply IsHomogeneous.sum
  intro e _
  have h (S : Finset V) :
      (∏ v ∈ S, X (v,value e ∘ w v) : MvPolynomial (Label V P) K).IsHomogeneous S.card := by
    induction S using Finset.induction_on with
    | empty => simp only [prod_empty,card_empty]; exact isHomogeneous_one _ _
    | @insert v S hv ih =>
      rw [prod_insert hv,card_insert_of_notMem hv,add_comm]
      exact (isHomogeneous_X K _).mul ih
  exact h univ

structure Network (P : Type) where
  vertices : ℕ → Type
  bits : ℕ → Type
  fv : ∀ n, Fintype (vertices n)
  fb : ∀ n, Fintype (bits n)
  wire : ∀ n, Wire (vertices n) P (bits n)

attribute [instance] Network.fv Network.fb

def family (K : Type) [Field K] (G : Network P) : Family K where
  vars n := Label (G.vertices n) P
  finite _ := by classical exact inferInstance
  poly n := partition K (G.wire n)

theorem in_vnp (K : Type) [Field K] (G : Network P)
    (hv : Bounded (fun n => Fintype.card (G.vertices n)))
    (hb : Bounded (fun n => Fintype.card (G.bits n))) : family K G ∈ VNP K := by
  classical
  have vars : Bounded (fun n => Fintype.card ((family K G).vars n)) := by
    obtain ⟨a,d,h⟩ := bounded_mul hv (constant (2^Fintype.card P))
    refine ⟨a,d,fun n => ?_⟩
    let e : (family K G).vars n ≃ G.vertices n × (P → Bool) := Equiv.refl _
    change Fintype.card ((family K G).vars n) ≤ _
    rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool]
    exact h n
  have cap := bounded_mul hv (constant (2^Fintype.card P * (Fintype.card P * 2 + 2) + 1))
  obtain ⟨a,d,deg⟩ := bounded_add cap (constant 1)
  obtain ⟨u,i,le⟩ := cap
  obtain ⟨b,j,size⟩ := hv
  refine ⟨⟨vars,⟨b,j,fun n => (homogeneous K (G.wire n)).totalDegree_le.trans (size n)⟩⟩,
    G.bits,G.fb,fun n => verifier K (G.wire n),hb,?_,fun n => verified K (G.wire n)⟩
  apply vbp_subset_vp
  apply vf_subset_vbp
  refine ⟨⟨?_,⟨a,d,fun n => (cost K (G.wire n)).degree_bound.trans (deg n)⟩⟩,
    u,i,fun n => ?_⟩
  · simp only [Fintype.card_sum]
    exact bounded_add vars hb
  · obtain ⟨_,tr,c⟩ := cost K (G.wire n)
    exact ⟨_,tr,c.trans (le n)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.LocalWitness
