import DeltaCircuitAlgebraicComplexity.ValiantGridOrientationBarrier

/-! Read only selected wires of the target. The unused terminals are
fixed, so different summands may place those terminals on different sides. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
open scoped Kronecker
variable {d m n : ℕ} {K : Type} [Field K] {y z : Format (Arena d) K}
    {P : (Arena d → ℝ) → ℝ → Prop}

def PinnedProbe (y : Format (Arena d) K) (P : (Arena d → ℝ) → ℝ → Prop) (n : ℕ) : Prop :=
  ∃ (Q : Type) (_fq : Fintype Q) (w : Q → Q → Arena d → y.alphabet),
    (sampled w y.data).rank = n ∧ ∀ h t, P h t → ∀ i j k s,
      (h s < t → w i j s = w i k s) ∧ (¬h s < t → w i j s = w k j s)

theorem PinnedProbe.pair (a : PinnedProbe y P m) (b : PinnedProbe z P n) :
    PinnedProbe (y.pair z) P (m*n) := by
  obtain ⟨Q,fq,w,full,l⟩ := a
  obtain ⟨R,fr,v,rank,r⟩ := b
  refine ⟨Q × R,inferInstance,probePair w v,?_,?_⟩
  · have eq : sampled (probePair w v) (y.pair z).data =
        sampled w y.data ⊗ₖ sampled v z.data := by ext i j; rfl
    refine (congrArg Matrix.rank eq).trans ?_
    rw [rank_product,full,rank]
  · intro h t p i j k s
    obtain ⟨l₁,l₂⟩ := l h t p i.1 j.1 k.1 s
    obtain ⟨r₁,r₂⟩ := r h t p i.2 j.2 k.2 s
    exact ⟨fun a => Prod.ext (l₁ a) (r₁ a),fun a => Prod.ext (l₂ a) (r₂ a)⟩

theorem PinnedProbe.point (a : Arena d → y.alphabet) (one : y.data a = 1) :
    PinnedProbe y P 1 := by
  let w := fun (_ _ : Unit) => a
  have eq : sampled w y.data = (1 : Matrix Unit Unit K) := by
    ext i j
    rw [Matrix.one_apply,ite_eq_left (Subsingleton.elim i j)]
    exact one
  exact ⟨Unit,inferInstance,w,by rw [eq,rank_one,Fintype.card_unit],
    fun _ _ _ _ _ _ _ => ⟨fun _ => rfl,fun _ => rfl⟩⟩

theorem pinned_unit (K : Type) [Field K] : PinnedProbe (oneBox (Arena d) K) P 1 :=
  .point (fun _ => ()) rfl

theorem pinned_line (K : Type) [Field K] (e : Fin d) (b : Bool)
    (face : ∀ h t, P h t → Faces h t e b) : PinnedProbe (demand K e) P 2 := by
  refine ⟨Bool,inferInstance,readLine e b,(congrArg Matrix.rank (sample_line K e b)).trans
    (rank_one.trans Fintype.card_bool),?_⟩
  intro h t p i j k s
  have f := face h t p
  constructor
  · intro l
    have ne : s ≠ tipAt e (!b) := fun eq => f.2 (eq ▸ l)
    simp [readLine,ne]
    rfl
  · intro r
    have ne : s ≠ tipAt e b := fun eq => r (eq.symm ▸ f.1)
    simp [readLine,ne]
    rfl

theorem pin_line (K : Type) [Field K] (e : Fin d) : PinnedProbe (demand K e) P 1 := by
  apply PinnedProbe.point (readLine e false false false)
  have q := congrArg (fun M : Matrix Bool Bool K => M false false) (sample_line K e false)
  exact q.trans (Matrix.one_apply_eq _)

theorem PinnedProbe.copies (a : PinnedProbe y P m) (N : ℕ) :
    PinnedProbe (Grid.copies y N) P (m^N) := by
  induction N with
  | zero => rw [pow_zero]; exact pinned_unit K
  | succ N ih => rw [pow_succ']; exact a.pair ih

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
