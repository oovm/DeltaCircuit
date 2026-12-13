import DeltaCircuitAlgebraicComplexity.ValiantGridPinnedSeparation

/-! A fixed matrix is read from every cut. Row and column labels
record exactly which inputs to fix before reading a rectangle. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
open scoped Kronecker
variable {d m n : ℕ} {K A B Q R : Type} [Field K] [Fintype Q] [Fintype R]
    {h : Arena d → ℝ} {t : ℝ} {y z : Format (Arena d) K}

def Labels (w : Q → Q → Arena d → A) (h : Arena d → ℝ) (t : ℝ) (m : ℕ) : Prop :=
  ∃ (U V : Type) (_fu : Fintype U) (_fv : Fintype V)
    (a : Q → U) (b : Q → V) (l : Q → V → Arena d → A) (r : U → Q → Arena d → A),
    Fintype.card U * Fintype.card V = m ∧
    (∀ i j s, h s < t → w i j s = l i (b j) s) ∧
    (∀ i j s, ¬h s < t → w i j s = r (a i) j s)

omit [Fintype Q] [Fintype R] in
theorem Labels.pair {w : Q → Q → Arena d → A} {v : R → R → Arena d → B}
    (a : Labels w h t m) (b : Labels v h t n) : Labels (probePair w v) h t (m*n) := by
  obtain ⟨U,V,fu,fv,i,j,l,r,eq,h₁,h₂⟩ := a
  obtain ⟨S,T,fs,ft,u,v,p,q,ep,g₁,g₂⟩ := b
  refine ⟨U × S,V × T,inferInstance,inferInstance,fun x => (i x.1,u x.2),
    fun x => (j x.1,v x.2),fun x y s => (l x.1 y.1 s,p x.2 y.2 s),
    fun x y s => (r x.1 y.1 s,q x.2 y.2 s),?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_prod,← eq,← ep,mul_mul_mul_comm]
  · exact fun _ _ _ a => Prod.ext (h₁ _ _ _ a) (g₁ _ _ _ a)
  · exact fun _ _ _ a => Prod.ext (h₂ _ _ _ a) (g₂ _ _ _ a)

theorem Labels.bound {w : Q → Q → Arena d → y.alphabet} (a : Labels w h t m)
    (f : Tensor (Arena d) y.alphabet K) :
    (sampled w f).rank ≤ m * levelRank h t (rebox y f) := by
  let := y.finite
  obtain ⟨U,V,fu,fv,i,j,l,r,eq,left,right⟩ := a
  let e := Equiv.sumCompl fun s => h s < t
  let L := fun x c (s : {s // h s < t}) => l x c s.val
  let D := fun b x (s : {s // ¬h s < t}) => r b x s.val
  have read (x u : Q) : sampled w f x u = Cut.flat e f (L x (j u)) (D (i x) u) := by
    apply congrArg f
    funext s
    obtain ⟨s | s,rfl⟩ := e.surjective s
    · rw [Cut.join,Equiv.symm_apply_apply]
      exact left x u s.val s.property
    · rw [Cut.join,Equiv.symm_apply_apply]
      exact right x u s.val s.property
  rw [← eq]
  exact rank_tiles (sampled w f) (Cut.flat e f) i j L D read

abbrev LabelCount (d : ℕ) := (Arena d → ℝ) → ℝ → ℕ

def LabelProbe (y : Format (Arena d) K) (m : ℕ) (cost : LabelCount d) : Prop :=
  ∃ (Q : Type) (_fq : Fintype Q) (w : Q → Q → Arena d → y.alphabet),
    (sampled w y.data).rank = m ∧ ∀ h t, Labels w h t (cost h t)

theorem LabelProbe.pair {f g : LabelCount d} (a : LabelProbe y m f) (b : LabelProbe z n g) :
    LabelProbe (y.pair z) (m*n) (f*g) := by
  obtain ⟨P,fp,w,full,l⟩ := a
  obtain ⟨S,fs,v,rank,r⟩ := b
  refine ⟨P × S,inferInstance,probePair w v,?_,fun h t => (l h t).pair (r h t)⟩
  have eq : sampled (probePair w v) (y.pair z).data =
      sampled w y.data ⊗ₖ sampled v z.data := by ext i j; rfl
  refine (congrArg Matrix.rank eq).trans ?_
  rw [rank_product,full,rank]

theorem LabelProbe.allocation {I : Type} [Fintype I] {cost : LabelCount d}
    {u : I → Format (Arena d) K} (a : LabelProbe y m cost) (f : FromFamily y u) :
    ∃ r : I → ℕ, m ≤ ∑ i, r i ∧ ∀ i h t, r i ≤ cost h t * levelRank h t (u i) := by
  obtain ⟨P,fp,w,full,labels⟩ := a
  obtain ⟨v,total,loc⟩ := f
  refine ⟨fun i => (sampled w (v i)).rank,?_,?_⟩
  · have le := sample_rank_total w v Finset.univ
    rwa [total,full] at le
  · intro i h t
    let := y.finite
    let := (u i).finite
    let := (rebox y (v i)).finite
    have mono : Restricts (u i).data (v i) := loc i
    exact ((labels h t).bound (y := y) (v i)).trans
      (Nat.mul_le_mul_left _ (Cut.monotone (Equiv.sumCompl fun s => h s < t) mono))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
