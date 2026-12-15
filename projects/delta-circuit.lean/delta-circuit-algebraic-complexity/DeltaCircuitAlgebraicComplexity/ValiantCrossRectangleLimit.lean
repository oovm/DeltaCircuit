import DeltaCircuitAlgebraicComplexity.ValiantCrossMiddleCapacity

/-! Transfer two ordered matrix observations with unequal alphabet sizes to the original four-terminal problem. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I] {m n e l : ℕ}

/-- Use three addresses of the first alphabet as probes for the
remaining two. No additional positions are needed. -/
theorem Residue.rectangle (X : Residue K I Q R S) (many : 3 ≤ n)
    (room : 2*n+l ≤ Fintype.card I)
    (small : 160 * (n * X.slack) + 27 * X.slack < Fintype.card Q) :
    n^2 * l ≤ 2 * Fintype.card Q ^ 2 := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ((Fin n ⊕ Fin n) ⊕ Fin l) ≤ Fintype.card I by
      simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using room)
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card (Fin n) by simpa)
  let a : Fin n ↪ I := ⟨fun i => f (.inl (.inl i)),
    fun _ _ h => Sum.inl.inj (Sum.inl.inj (f.injective h))⟩
  let c : Fin n ↪ I := ⟨fun i => f (.inl (.inr i)),
    fun _ _ h => Sum.inr.inj (Sum.inl.inj (f.injective h))⟩
  let b : Fin l ↪ I := ⟨fun i => f (.inr i), fun _ _ h => Sum.inr.inj (f.injective h)⟩
  have ab (x y) : b y ≠ a x := fun h => by cases f.injective h
  have ac (x z) : c z ≠ a x := fun h => by cases Sum.inl.inj (f.injective h)
  have bc (y z) : c z ≠ b y := fun h => by cases f.injective h
  have bound := X.middle_capacity a c b p ab ac bc (by simpa only [Fintype.card_fin] using small)
  rw [Fintype.card_fin,Fintype.card_fin] at bound
  rw [show n^2*l = n*(l*n) by ring]
  exact bound

/-- The middle group is charged only in the number of available
addresses, not in the rank error. -/
theorem Scheme.rectangle_limit [Infinite K] (X : Scheme K (Fin (m+1)) Q R S)
    (size : Fintype.card Q ≤ m+1) (many : 3*e + 15 ≤ m)
    (cap : Fintype.card R + Fintype.card S ≤ 2 * Fintype.card Q + e)
    (probes : 3 ≤ n) (room : 2*n+l ≤ m)
    (small : 160 * (n*e) + 27*e < Fintype.card Q) :
    n^2*l ≤ 2 * Fintype.card Q ^ 2 := by
  obtain ⟨Y,ha,hd⟩ := X.full_target size many cap
  obtain ⟨u,v,hu,hv,⟨Z⟩⟩ := Y.residue 0 ha hd
  have budget : Z.slack ≤ e := by
    simp only [Residue.slack,Fintype.card_fin]
    omega
  have count : Fintype.card {i : Fin (m+1) // i ≠ 0} = m := by
    rw [Fintype.card_subtype_compl (fun i : Fin (m+1) => i = 0),Fintype.card_subtype_eq,
      Fintype.card_fin,Nat.add_sub_cancel]
  exact Z.rectangle probes (by rwa [count]) (lt_of_le_of_lt
    (Nat.add_le_add (Nat.mul_le_mul_left 160 (Nat.mul_le_mul_left n budget))
      (Nat.mul_le_mul_left 27 budget)) small)

/-- Both input matrices are measured over their original field. -/
theorem Joint.rectangle_limit {F G : EndMat (I × Q) K} (h : Joint F G)
    (size : Fintype.card Q ≤ Fintype.card I) (many : 3*e + 16 ≤ Fintype.card I)
    (cap : F.rank + G.rank ≤ 2 * Fintype.card Q + e)
    (probes : 3 ≤ n) (room : 2*n+l < Fintype.card I)
    (small : 160 * (n*e) + 27*e < Fintype.card Q) :
    n^2*l ≤ 2 * Fintype.card Q ^ 2 := by
  obtain ⟨X⟩ := h.scheme
  let m := Fintype.card I - 1
  have eq : m + 1 = Fintype.card I := by unfold m; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (m+1)) ≤ Fintype.card I by rw [Fintype.card_fin,eq])
  exact ((X.select f).extend (algebraMap K (AlgebraicClosure K))).rectangle_limit
    (e := e) (by omega) (by omega) (by simpa only [Fintype.card_fin] using cap)
    probes (by omega) small

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
