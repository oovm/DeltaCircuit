import DeltaCircuitAlgebraicComplexity.ValiantCrossTripleCapacity

/-! The original pair of opposite flattenings bounds the number of simultaneously readable triples. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I] {m n e : ℕ}

/-- A single implementation with small slack must encode every triple
in the eight observations, even if its initial strips were deficient. -/
theorem Scheme.triple_limit [Infinite K] (X : Scheme K (Fin (m+1)) Q R S)
    (size : Fintype.card Q ≤ m+1) (many : 3*e + 15 ≤ m)
    (cap : Fintype.card R + Fintype.card S ≤ 2 * Fintype.card Q + e)
    (room : 3*n ≤ m) (small : 17 * (n*e) < Fintype.card Q) :
    n^3 ≤ 8 * Fintype.card Q ^ 2 := by
  obtain ⟨Y,ha,hd⟩ := X.full_target size many cap
  obtain ⟨u,v,hu,hv,⟨Z⟩⟩ := Y.residue 0 ha hd
  have budget : Z.slack ≤ e := by
    simp only [Residue.slack,Fintype.card_fin]
    omega
  by_contra! large
  have count : Fintype.card {i : Fin (m+1) // i ≠ 0} = m := by
    rw [Fintype.card_subtype_compl (fun i : Fin (m+1) => i = 0),Fintype.card_subtype_eq,
      Fintype.card_fin,Nat.add_sub_cancel]
  have charge := Z.charge (n := n) (by rwa [count]) large
  exact (not_le_of_gt small)
    (charge.trans (Nat.mul_le_mul_left 17 (Nat.mul_le_mul_left n budget)))

/-- Factor once over the original field, then change coordinates over
the algebraic closure. All dimensions in the conclusion are original. -/
theorem Joint.triple_limit {F G : EndMat (I × Q) K} (h : Joint F G)
    (size : Fintype.card Q ≤ Fintype.card I) (many : 3*e + 16 ≤ Fintype.card I)
    (cap : F.rank + G.rank ≤ 2 * Fintype.card Q + e)
    (room : 3*n < Fintype.card I) (small : 17 * (n*e) < Fintype.card Q) :
    n^3 ≤ 8 * Fintype.card Q ^ 2 := by
  obtain ⟨X⟩ := h.scheme
  let m := Fintype.card I - 1
  have eq : m + 1 = Fintype.card I := by unfold m; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (m+1)) ≤ Fintype.card I by rw [Fintype.card_fin,eq])
  exact ((X.select f).extend (algebraMap K (AlgebraicClosure K))).triple_limit
    (e := e) (by omega) (by omega) (by simpa only [Fintype.card_fin] using cap)
    (by omega) small

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
