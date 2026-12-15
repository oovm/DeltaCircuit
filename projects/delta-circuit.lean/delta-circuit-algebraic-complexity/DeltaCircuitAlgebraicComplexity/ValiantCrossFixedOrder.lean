import DeltaCircuitAlgebraicComplexity.ValiantCrossFreePair

/-! Keep an arbitrarily large middle alphabet and recover a coefficient without reordering the product. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S Z J : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [DecidableEq I] [Fintype Z] [Fintype J]

namespace Residue

theorem free_triple (X : Residue K I Q R S) (w : Z → K) (a c : J → I) (b : Z → I)
    (i k : Z → J) (t : I) :
    (∑ z, w z • X.response t (a (i z)) (b z) (c (k z))).rank ≤
    (∑ z, w z • word X.L (a (i z)) (b z) (c (k z))).rank +
    (∑ z, w z • word X.N (a (i z)) (b z) (c (k z))).rank +
      3 * (Fintype.card J * X.slack) := by
  refine (read_cap w (fun z => word X.L (a (i z)) (b z) (c (k z)))
    (fun z => word X.N (a (i z)) (b z) (c (k z))) _
    (fun z => X.loss t (a (i z)) (b z) (c (k z))) (X.Y t)
    (fun z => X.telescope t _ _ _)).trans (Nat.add_le_add_left ?_ _)
  simp only [loss,smul_add,Finset.sum_add_distrib]
  have u := X.front w a i (fun z => X.N (b z) * X.N (c (k z))) t
  have v := X.middle w a c i k (fun z => b z) t
  have r := X.back w c k (fun z => X.L (a (i z)) * X.L (b z)) t
  exact (rank_plus _ _).trans ((Nat.add_le_add ((rank_plus _ _).trans
    (Nat.add_le_add u v)) r).trans (by omega))

theorem only_order (X : Residue K I Q R S) (w : Z → K) (a c : J → I) (b : Z → I)
    (i k : Z → J) (t : I) (hb : ∀ z, b z ≠ t) (hc : ∀ z, c (k z) ≠ t)
    (v : X.quiet w (a ∘ i) b (c ∘ k)) :
    (action (keep w (a ∘ i) t) X.N b (c ∘ k)).rank ≤ 3 * (Fintype.card J * X.slack) := by
  have r := X.free_triple w a c b i k t
  simp only [quiet,Function.comp_apply] at v
  rw [v.1,v.2,rank_zero,zero_add,zero_add] at r
  unfold action
  refine le_trans (le_of_eq (congrArg Matrix.rank (Finset.sum_congr rfl ?_))) r
  intro z _
  by_cases h : a (i z) = t <;> simp [keep,response,hit,h,hb z,hc z]

/-- Three probes substitute for recording the opposite order.
The probe addresses may belong to the first alphabet. -/
theorem fixed_order (X : Residue K I Q R S) (w : Z → K) (b : Z → I)
    (c : J → I) (k : Z → J) (t u : I) (away : ∀ z, b z ≠ t)
    (p : Fin 3 ↪ I) (hb : ∀ x z, b z ≠ p x) (hc : ∀ x j, c j ≠ p x)
    (low : (action w X.N b (c ∘ k)).rank ≤ 3 * (Fintype.card J * X.slack))
    (full : Fintype.card Q ≤ (∑ z, keep w (c ∘ k) t z • hit K Q (b z) u).rank) :
    Fintype.card Q ≤ 160 * (Fintype.card J * X.slack) + 27 * X.slack := by
  have g (x : Fin 3) := X.hidden_pair w b c k (p x) (hb x) (hc x) low
  have h := X.three_probes (action w X.L b (c ∘ k)) (i := p 0) (j := p 1) (k := p 2)
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
    (g 0) (g 1) (g 2)
  have a := X.active_pair w b c k t away low
  have l := X.left_floor (keep w (c ∘ k) t) b u (p 0) (hb 0) full
  omega

end Residue

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
