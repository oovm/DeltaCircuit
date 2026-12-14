import DeltaCircuitAlgebraicComplexity.ValiantSweepRigid

/-! Actual distant zeroes of a single relation determine its coefficients
up to scale, without mentioning auxiliary weights or discarded rows. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live Mixed Profile
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype J] {d m k n t : ℕ} {a b : Q}
  {g : J → Ports Q d → K} {v : J → K} {p : J} {E : Finset (Ports Q d)}

def checks (g : J → Ports Q d → K) (k : ℕ) (v : J → K) (z : Ports Q d) : Prop :=
  Off z ∧ k < (breaksAt z).card ∧ combine g v z = 0

theorem pull_screen (g : J → Ports Q d → K) (v : J → K) (k : ℕ) (z : Ports Q d) :
    combine (screened g k) v z = sieve K k z * combine g v z := by
  unfold combine screened
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem original_checks (rigid : Rigid (screened g k) Off E n p v) :
    Rigid g (checks g k v) ∅ n p v := by
  let _ : DecidableEq (Ports Q d) := fun _ _ => Classical.propDecidable _
  refine ⟨rigid.1,fun _ hz _ => hz.2.2,?_⟩
  intro D small u quiet sub
  apply rigid.2.2 D small u _ sub
  intro z off out
  rw [pull_screen]
  by_cases zero : sieve K k z = 0
  · rw [zero,zero_mul]
  have rel := rigid.2.1 z off (fun h => out (mem_union_left _ h))
  rw [pull_screen] at rel
  have ok : checks g k v z := ⟨off,sieve_far off zero,(mul_eq_zero.mp rel).resolve_left zero⟩
  have keep : z ∉ ∅ ∪ D := by simpa using (show z ∉ D from fun h => out (mem_union_right _ h))
  rw [quiet z ok keep,mul_zero]

variable [Fintype Q]

def RigidTable (K : Type) [Field K] (d m k n t : ℕ) (a b : Q) : Prop :=
  (∃ c, Admits d m t c ∧ ∀ i, c i 0 = true) ∧
  ∃ (g : Index d t → Ports Q d → K) (p : Index d t) (v : Index d t → K),
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z) ∧
    (∀ i c, BlockCut.Respects c (design i).blocks →
      Separated (fun x y => g i (join c x y)) (2^(design i).bits)) ∧
    Rigid g (checks g k v) ∅ n p v ∧
    Heavy g (fun i => charge (Fintype.card Q) d k * 2^(design i).bits) m n v ∧
    ∀ c, Admits d m t c → (∀ i, c i 0 = true) → Meets (used v) d c

theorem formula_rigid [DecidableEq Q]
    (small : Formula (entry K (List.range (d+1)) a b) (2^t))
    (long : 2^m < 2*(d+1)) (hd : m ≤ d) (base : allowance d t < Fintype.card Q ^ m)
    (few : Fintype.card (Index d t) * (charge (Fintype.card Q) d k * allowance d t +
      Fintype.card (Index d t) ^ 2 * n) < Fintype.card Q ^ m) :
    RigidTable K d m k n t a b := by
  have rep := products_of_formula List.nodup_range (by simp) small
  obtain ⟨g,eq,low,_⟩ := of_products rep base
  let r := fun i : Index d t => charge (Fintype.card Q) d k * 2^(design i).bits
  have budget : Fintype.card (Index d t) * ((∑ i, r i) + Fintype.card (Index d t) ^ 2 * n) <
      Fintype.card Q ^ m := by
    unfold r
    rw [← mul_sum]
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (allowance_le d t)) _)).trans_lt few
  obtain ⟨E,p,v,size,wrong,rigid,big⟩ := choose_rigid (screened_eq k eq) hd budget
  refine ⟨oriented t long,g,p,v,eq,low,original_checks rigid,?_,fun c hc root => ?_⟩
  · have same : live line (combine g v) = live line (combine (screened g k) v) := by
      ext x
      simp only [live,mem_filter,pull_screen,sieve_diag K k (show (line x).1 = (line x).2 from rfl),one_mul]
    unfold Heavy
    rw [same]
    exact big
  · exact rigid_cross a size wrong rigid big root
      (fun i => (sieve_cost K (c i) d k).mul (low i _ (hc i).1))
      (fun i => by rw [← across_card]; exact (hc i).2)

theorem collapse_rigid (small : Chain.family K ∈ VF K) :
    ∃ l : ℕ, ∀ k h d W : ℕ, let p := 8*l+1; let m := p + spanNeeded p k h
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ allowance d t < w^p ∧
          ∀ a b : Fin w, RigidTable K d m k (w^h) t a b := by
  obtain ⟨_,A,l,form⟩ := Chain.collapse small (Path.family_in_vbp K)
  refine ⟨l,fun k h d W hd long => ?_⟩
  obtain ⟨w,t,wide,fit,few⟩ := Live.scale A l d (8*l+1) (W+2^d+1)
  have two_pos : 0 < (2 : ℕ)^d := by positivity
  rw [Nat.choose_self,mul_one] at few
  refine ⟨w,t,by omega,few,fun a b => ?_⟩
  obtain ⟨_,tr,cost⟩ := Path.project_formula (branch K (List.range (d+1)) a b) (form _)
  have bound : Formula (entry K (List.range (d+1)) a b) (2^t) := ⟨_,tr,cost.trans fit⟩
  apply formula_rigid bound long hd
  · rw [Fintype.card_fin]
    exact few.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
  · rw [Fintype.card_fin w,pow_add w (8*l+1)]
    have gap := core_budget (h := h) (by omega) (by omega) few k
    exact (Nat.mul_le_mul_right _ ((count_le d t).trans few.le)).trans_lt
      (Nat.mul_lt_mul_of_pos_left gap (pow_pos (by omega) _))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
