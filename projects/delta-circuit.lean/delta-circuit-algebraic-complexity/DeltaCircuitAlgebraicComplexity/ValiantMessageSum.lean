import DeltaCircuitAlgebraicComplexity.ValiantCompressedRank

/-!
One additive implementation must answer every pair of alternating words.
Summands have independent encoders, scalings and response functions.
A bounded weight check can be selected independently in each summand.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Address
open Matrix MvPolynomial

variable {K A B X : Type} [Field K] [Fintype A] [Fintype B] [Fintype X]
  {n W : ℕ}

/-- Each sender can attach a field scalar to its message. The receiver
may use a different arbitrary response table in every summand. -/
structure Protocol (A B X K : Type) where
  send : A → X → B
  factor : A → X → K
  reply : A → B → X → K

def Protocol.output (P : Protocol A B X K) : Matrix X X K :=
  Matrix.of fun x y => ∑ i, P.factor i x * P.reply i (P.send i x) y

theorem Protocol.rank_le (P : Protocol A B X K) :
    P.output.rank ≤ Fintype.card A * Fintype.card B := by
  classical
  let L : Matrix X (A × B) K := Matrix.of fun x z =>
    if P.send z.1 x = z.2 then P.factor z.1 x else 0
  let R : Matrix (A × B) X K := Matrix.of fun z y => P.reply z.1 z.2 y
  have eq : P.output = L * R := by
    ext x y
    simp only [output, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, L, R]
    simp [ite_mul]
  rw [eq, ← Fintype.card_prod]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

def Protocol.gate (P : Protocol A B (Index n) K) (T : A → Check K n W) :
    Protocol A (B × Fin ((n+2)*W+1)) (Index n) K where
  send i x := (P.send i x, ⟨color (T i) x,Nat.lt_succ_of_le (color_le _ _)⟩)
  factor := P.factor
  reply i z y := if z.2.val = color (T i) y then P.reply i z.1 y else 0

omit [Fintype B] in
theorem Protocol.gate_read (P : Protocol A B (Index n) K) (T : A → Check K n W)
    (x y : Index n) :
    (P.gate T).output x y = ∑ i, if Finsupp.weight (T i).weight (addr x y) = (T i).level
      then P.factor i x * P.reply i (P.send i x) y else 0 := by
  simp [output, gate, same_color, mul_ite]

/-- Charge only errors in one final check. The checks inside the sum
are already included in the individual message counts. -/
theorem gate_errors {V : ℕ} (P : Protocol A B (Index n) K) (T : A → Check K n W)
    (outer : Check K n V) (q : MvPolynomial (Vars n) K)
    (eq : table q = (P.gate T).output) :
    (n+1)^(n+1) ≤ ((n+2)*V+1) * (Fintype.card A * (Fintype.card B * ((n+2)*W+1)))
      + (outer.errors q).card := by
  have h := rank_errors outer q
  rw [eq] at h
  apply h.trans
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  simpa using (P.gate T).rank_le

/-- A compressed chain with a fixed relabeling in each summand is a special case. -/
def compressedProtocol {r : ℕ} (h : A → Fin (n+1) → Fin r) (a : A → K) :
    Protocol A (Word (Fin r) (n+1)) (Index n) K where
  send i x := h i ∘ x
  factor i _ := a i
  reply i z y := if z = h i ∘ y then 1 else 0

theorem compressed_read {r : ℕ} (h : A → Fin (n+1) → Fin r) (a : A → K) :
    table (∑ i, C (a i) * Compressed.candidate K (h i)) =
      (compressedProtocol h a).output := by
  ext x y
  rw [table, Matrix.of_apply, coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_C_mul]
  exact congrArg (a i * ·) (Compressed.table_entry K (h i) x y)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Address
