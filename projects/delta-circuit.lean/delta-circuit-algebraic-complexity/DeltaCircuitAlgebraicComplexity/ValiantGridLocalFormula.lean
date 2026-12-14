import DeltaCircuitAlgebraicComplexity.ValiantGridOrder

/-! Read the purported assignment from the source ports and run the local
verifier on it. A small ordinary formula passes every one-hot test even
though these tests already force exponential width for a one-pass scan. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
open LocalWitness MvPolynomial Finset

variable {n : ℕ}

def guess (z : Record n) (a : Edge n) := z (source a) (a.1,true)

theorem guess_view (e : Assignment n) : guess (view e) = e :=
  funext fun a => (ends e a).1

def bit (K : Type) [Field K] (a : Edge n) : MvPolynomial (Variables n) K :=
  ∑ u ∈ univ.filter (fun u : Port → Bool => u (a.1,true)), X (source a,u)

theorem bit_read (K : Type) [Field K] (z : Record n) (a : Edge n) :
    eval (light K z) (bit K a) = if guess z a then 1 else 0 := by
  rw [bit,map_sum]
  simp [light,guess]
  split <;> simp_all

theorem bit_cost (K : Type) [Field K] (a : Edge n) : Formula (bit K a) 16 := by
  obtain ⟨_,tr,c⟩ := Formula.sum (s := 0) (univ.filter (fun u : Port → Bool => u (a.1,true)))
    (fun u => (X (source a,u) : MvPolynomial (Variables n) K))
    (fun _ _ => ⟨_,Tree.leaf (.inr ⟨_,rfl⟩),le_rfl⟩)
  refine ⟨_,tr,c.trans ?_⟩
  simp only [zero_add,mul_one]
  exact (card_le_univ _).trans (by simp [Port])

def localCheck (K : Type) [Field K] (n : ℕ) :=
  bind₁ (Sum.elim X (bit K)) (verifier K (wire n))

theorem local_cost (K : Type) [Field K] (n : ℕ) :
    Formula (localCheck K n) (2753 * (n+1)^2) := by
  obtain ⟨s,tr,c⟩ := verifier_cost K n
  obtain ⟨_,t,d⟩ := tr.substitute (Sum.elim X (bit K)) (c := 16) (by
    rintro (x|a)
    · exact ⟨_,Tree.leaf (.inr ⟨x,rfl⟩),Nat.zero_le _⟩
    · exact bit_cost K a)
  refine ⟨_,t,d.trans ?_⟩
  have pos : 0 < (n+1)^2 := by positivity
  omega

theorem local_read (K : Type) [Field K] (z : Record n) :
    eval (light K z) (localCheck K n) = test K z := by
  classical
  have eq : (eval (light K z)).comp (bind₁ (Sum.elim X (bit K))).toRingHom =
      (eval (light K z)).comp (specialize K (Variables n) (guess z)).toRingHom := by
    ext x
    · simp [specialize]
    · cases x <;> simp [specialize,bit_read]
  have same := DFunLike.congr_fun eq (verifier K (wire n))
  change eval (light K z) (localCheck K n) =
    eval (light K z) (specialize K _ (guess z) (verifier K (wire n))) at same
  rw [same,verifier,map_prod]
  simp only [factor_read,map_prod,eval_X,light]
  rw [test,record_read]
  split
  · rename_i h
    obtain ⟨e,rfl⟩ := h
    rw [guess_view]
    exact prod_eq_one fun v _ => ite_eq_left rfl
  · rename_i h
    have bad : view (guess z) ≠ z := fun he => h ⟨_,he⟩
    obtain ⟨v,hv⟩ := Function.ne_iff.mp bad
    exact prod_eq_zero (mem_univ v) (ite_eq_right (Ne.symm hv))

def localFamily (K : Type) [Field K] : Family K where
  vars := Variables
  finite _ := inferInstance
  poly := localCheck K

theorem local_vf (K : Type) [Field K] : localFamily K ∈ VF K := by
  refine ⟨⟨⟨16,2,fun n => ?_⟩,⟨2754,2,fun n => ?_⟩⟩,2753,2,local_cost K⟩
  · change Fintype.card (Variables n) ≤ _
    simp [Variables,Label,Vertex,Port,pow_two,mul_comm]
  · apply (local_cost K n).degree_bound.trans
    have pos : 0 < (n+1)^2 := by positivity
    omega

theorem local_width {K R : Type} [Field K] [Fintype R] [DecidableEq R]
    (hn : 2 ≤ n) (w : Steps n R K) (order : List (Vertex n)) (a b : R)
    (nd : order.Nodup) (len : order.length = (n+1)^2)
    (ok : ∀ z, scan w order z a b = eval (light K z) (localCheck K n)) :
    2 ^ (n+2) ≤ Fintype.card R :=
  scan_width hn w order a b nd len fun z => (ok z).trans (local_read K z)

end DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
