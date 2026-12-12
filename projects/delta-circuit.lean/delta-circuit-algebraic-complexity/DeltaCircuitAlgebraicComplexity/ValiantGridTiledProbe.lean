import DeltaCircuitAlgebraicComplexity.ValiantGridRankTiles

/-! A probe fixes the output coordinates being sampled before the cut
is chosen. Each cut may use its own pair of labels to read that same probe. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {d : ℕ} {K Q P A : Type} [Field K] [Fintype Q] [Fintype P]
  {y z : Format (Arena d) K} {h : Arena d → ℝ} {t : ℝ}

def sampled (w : Q → Q → Arena d → A) (f : Tensor (Arena d) A K) : Matrix Q Q K :=
  Matrix.of fun i j => f (w i j)

def rebox (z : Format (Arena d) K) (f : Tensor (Arena d) z.alphabet K) :
    Format (Arena d) K := ⟨z.alphabet,z.finite,f⟩

def Tiled (z : Format (Arena d) K) (w : Q → Q → Arena d → z.alphabet)
    (h : Arena d → ℝ) (t : ℝ) : Prop :=
  ∃ (R C : Type) (_fr : Fintype R) (_fc : Fintype C)
    (a : Q → R) (b : Q → C) (l : Q → C → Arena d → z.alphabet)
    (r : R → Q → Arena d → z.alphabet),
    Fintype.card R * Fintype.card C * levelRank h t z ≤ Fintype.card Q ∧
    (∀ i j s, h s < t → w i j s = l i (b j) s) ∧
    (∀ i j s, ¬h s < t → w i j s = r (a i) j s)

theorem Tiled.bound {w : Q → Q → Arena d → z.alphabet}
    (a : Tiled z w h t) (f : Tensor (Arena d) z.alphabet K) :
    (sampled w f).rank * levelRank h t z ≤ Fintype.card Q * levelRank h t (rebox z f) := by
  let := z.finite
  obtain ⟨R,C,fr,fc,u,v,l,r,cap,left,right⟩ := a
  let e := Equiv.sumCompl fun s => h s < t
  let L := fun i c (s : {s // h s < t}) => l i c s.val
  let D := fun b j (s : {s // ¬h s < t}) => r b j s.val
  have eq (i j : Q) : sampled w f i j = Cut.flat e f (L i (v j)) (D (u i) j) := by
    apply congrArg f
    funext s
    obtain ⟨s | s,rfl⟩ := e.surjective s
    · rw [Cut.join,Equiv.symm_apply_apply]
      exact left i j s.val s.property
    · rw [Cut.join,Equiv.symm_apply_apply]
      exact right i j s.val s.property
  have le := rank_tiles (sampled w f) (Cut.flat e f) u v L D eq
  refine (Nat.mul_le_mul_right _ le).trans ?_
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ cap

def probePair {A B : Type} (w : Q → Q → Arena d → A) (v : P → P → Arena d → B)
    (i j : Q × P) (s : Arena d) : A × B := (w i.1 j.1 s,v i.2 j.2 s)

theorem Tiled.pair {w : Q → Q → Arena d → z.alphabet} {v : P → P → Arena d → y.alphabet}
    (a : Tiled z w h t) (b : Tiled y v h t) :
    Tiled (z.pair y) (probePair w v) h t := by
  let := z.finite
  let := y.finite
  obtain ⟨R,C,fr,fc,u,v₁,l,r,cap,left,right⟩ := a
  obtain ⟨S,D,fs,fd,u',v₂,l',r',cap',left',right'⟩ := b
  refine ⟨R × S,C × D,inferInstance,inferInstance,fun i => (u i.1,u' i.2),
    fun j => (v₁ j.1,v₂ j.2),fun i c s => (l i.1 c.1 s,l' i.2 c.2 s),
    fun b j s => (r b.1 j.1 s,r' b.2 j.2 s),?_,?_,?_⟩
  · have eq : levelRank h t (z.pair y) = levelRank h t z * levelRank h t y :=
      Cut.product (Equiv.sumCompl fun s => h s < t) z.data y.data
    rw [eq,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul cap cap')
  · exact fun i j s hs => Prod.ext (left _ _ _ hs) (left' _ _ _ hs)
  · exact fun i j s hs => Prod.ext (right _ _ _ hs) (right' _ _ _ hs)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
