import DeltaCircuitAlgebraicComplexity.ValiantGridLineProbe

/-! Fix one endpoint of every pair as a row endpoint. A single
full-rank probe then covers every cut that does not reverse a split pair. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
open scoped Kronecker
variable {d : ℕ} {K : Type} [Field K] {z y : Format (Arena d) K}
  {σ : Fin d → Bool} {p c : ℝ}

def Aligned (σ : Fin d → Bool) (h : Arena d → ℝ) (t : ℝ) : Prop :=
  ∀ e, h (tipAt e (!(σ e))) < t → h (tipAt e (σ e)) < t

def Oriented (σ : Fin d → Bool) (z : Format (Arena d) K) : Prop :=
  ∃ (Q : Type) (_fq : Fintype Q) (w : Q → Q → Arena d → z.alphabet),
    0 < Fintype.card Q ∧ (sampled w z.data).rank = Fintype.card Q ∧
    ∀ h t, Aligned σ h t → Tiled z w h t

theorem oriented_unit (K : Type) [Field K] (σ : Fin d → Bool) :
    Oriented σ (oneBox (Arena d) K) := by
  let w := fun (_ _ : Unit) (_ : Arena d) => ()
  have eq : sampled w (oneBox (Arena d) K).data = (1 : Matrix Unit Unit K) := by
    ext i j
    rw [Matrix.one_apply,ite_eq_left (Subsingleton.elim i j)]
    rfl
  refine ⟨Unit,inferInstance,w,by simp,(congrArg Matrix.rank eq).trans rank_one,?_⟩
  intro h t _
  refine ⟨Unit,Unit,inferInstance,inferInstance,id,id,w,w,?_,
    fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  simp only [Fintype.card_unit,one_mul]
  exact (Cut.unit_value (Equiv.sumCompl fun s => h s < t) K).le

theorem oriented_line (K : Type) [Field K] (σ : Fin d → Bool) (e : Fin d) :
    Oriented σ (demand K e) := by
  refine ⟨Bool,inferInstance,readLine e (σ e),by simp,?_,fun h t a =>
    tiled_line K e _ h t (a e)⟩
  exact (congrArg Matrix.rank (sample_line K e (σ e))).trans rank_one

theorem Oriented.pair (a : Oriented σ z) (b : Oriented σ y) :
    Oriented σ (z.pair y) := by
  obtain ⟨Q,fq,w,hq,eq,tile⟩ := a
  obtain ⟨P,fp,v,hp,ep,tile'⟩ := b
  refine ⟨Q × P,inferInstance,probePair w v,?_,?_,
    fun h t aligned => (tile h t aligned).pair (tile' h t aligned)⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_pos hq hp
  · have prod : sampled (probePair w v) (z.pair y).data =
        sampled w z.data ⊗ₖ sampled v y.data := by ext i j; rfl
    refine (congrArg Matrix.rank prod).trans ?_
    rw [rank_product,eq,ep,Fintype.card_prod]

theorem Targets.oriented (a : Targets d K c z p) (σ : Fin d → Bool) : Oriented σ z := by
  induction a with
  | empty => exact oriented_unit K σ
  | single e => exact oriented_line K σ e
  | pair _ _ i j => exact i.pair j

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
