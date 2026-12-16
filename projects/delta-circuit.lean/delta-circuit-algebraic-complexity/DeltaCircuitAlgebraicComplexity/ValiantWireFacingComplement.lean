import DeltaCircuitAlgebraicComplexity.ValiantWireFacingAnchor

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E : Type} [Field K] [Fintype E] {w : ℕ}

variable {F G : Table E K w} {p : Press E K w} {z : Input E w}

omit [Fintype E] in
/-- A sampler is local at every individual endpoint. -/
theorem sample_splice (z : Input E w) (c : Ends E Bool) (x y : Input E 2) :
    sampleBits z (splice c x y) = splice c (sampleBits z x) (sampleBits z y) := by
  apply Prod.ext <;> funext e <;> simp only [sampleBits,splice] <;> split <;> rfl

theorem sample_rank (z : Input E w) (p : Press E K w) (c : Ends E Bool)
    (F : Table E K w) : cutRank c (p.run F ∘ sampleBits z) ≤ cutRank c F := by
  let A := Matrix.of fun x y => p.run F (splice c x y)
  have eq : Matrix.of (fun x y => (p.run F ∘ sampleBits z) (splice c x y)) =
      A.submatrix (sampleBits z) (sampleBits z) := by
    ext x y
    simp only [A,of_apply,submatrix_apply,Function.comp_apply,sample_splice]
  refine le_trans ?_ (p.rank c F)
  unfold cutRank
  rw [eq]
  exact Matrix.rank_submatrix_le _ _ _

abbrev Choices (L : Finset E) := ↥L → Fin 2

def experiment (L : Finset E) (s : E → Bool) (x y : Choices L) :=
  orient s (query L (fun _ => 0) x y)

omit [Fintype E] in
theorem experiment_at (L : Finset E) (s : E → Bool) (x y : Choices L) (e : E) :
    (experiment L s x y).1 e = (experiment L s x y).2 e ↔
      ∀ he : e ∈ L, x ⟨e,he⟩ = y ⟨e,he⟩ := by
  by_cases he : e ∈ L <;> cases hs : s e <;> simp [experiment,query,orient,fill,hs,he]
  exact eq_comm

theorem experiment_diag {L : Finset E} (sub : L ⊆ mismatch z) (s : E → Bool)
    (x y : Choices L) :
    (∀ e ∈ mismatch z, (experiment L s x y).1 e = (experiment L s x y).2 e) ↔ x = y := by
  constructor
  · intro h
    funext i
    exact (experiment_at L s x y i).mp (h _ (sub i.property)) i.property
  · rintro rfl e _
    exact (experiment_at L s x x e).mpr fun _ => rfl

def probeMatrix (p : Press E K w) (z : Input E w) (L : Finset E) (s : E → Bool)
    (G : Table E K w) : Matrix (Choices L) (Choices L) K :=
  Matrix.of fun x y => p.run G (sampleBits z (experiment L s x y))

theorem BottomHit.complement_rank (h : BottomHit F p z) (total : F + G = agree K)
    (L : Finset E) (proper : L ⊂ mismatch z) (s : E → Bool) :
    (probeMatrix p z L s G).rank = 2^L.card := by
  obtain ⟨e,he,out⟩ := Finset.exists_of_ssubset proper
  let D := fun x => -( (-1 : K)^(reversedBits z (experiment L s x x).1).card * p.run F z)
  have nz (x) : D x ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr
    one_ne_zero)) h.hit)
  have eq : probeMatrix p z L s G = Matrix.diagonal D := by
    ext x y
    have fixed := (experiment_at L s x y e).mpr (fun mem => (out mem).elim)
    rw [probeMatrix,Matrix.of_apply,h.cancel total he _ fixed,h.binary,
      Matrix.diagonal_apply]
    by_cases same : x = y
    · subst y
      rw [ite_eq_left ((experiment_diag proper.1 s x x).mpr rfl),ite_eq_left rfl]
    · rw [ite_eq_right (mt (experiment_diag proper.1 s x y).mp same),ite_eq_right same,neg_zero]
  rw [eq,Matrix.rank_diagonal]
  let all : {x // D x ≠ 0} ≃ Choices L :=
    ⟨Subtype.val,fun x => ⟨x,nz x⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr all]
  simp [Choices]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
