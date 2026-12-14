import DeltaCircuitAlgebraicComplexity.ValiantSweepSourceTest

/-! Use one extra width power for erasures, retaining the same
weights, source, two partners and global witness as the rigid test. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {d m t h : ℕ}

def TestedBoxes (f : Atom d t → Ports Q d → K) (m n r : ℕ) : Prop :=
  ∃ i, ∀ c, Fits i c → c 0 = true → m ≤ (boundary c d).card →
    ∃ (j k : Atom d t) (L T : Ports Q d → Prop),
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (∀ x y, L x → T y → Off (join c x y)) ∧
      (∀ x y, ∑ s, boxRow f i c L T s x y = 0) ∧
      BoxHigh (boxRow f i c L T j) (Fintype.card (Atom d t) * n) ∧
      BoxHigh (boxRow f i c L T k) n ∧
      SourceTest f c L T i j k r ∧
      ∃ z, Off z ∧ f j z + f k z ≠ 0 ∧ ∃ l, l ≠ j ∧ l ≠ k ∧ f l z ≠ 0

theorem source_power {w G : ℕ} (wide : 2 ≤ w) (pos : 1 ≤ G) (h : ℕ) :
    G * w^h + w^h ≤ G * w^(h+1) := by
  have le : w^h ≤ G * w^h := by simpa using Nat.mul_le_mul_right (w^h) pos
  rw [pow_succ,← mul_assoc]
  have gap := Nat.mul_le_mul_left (G*w^h) wide
  omega

theorem source_boxes {f : Atom d t → Ports Q d → K} (pure : Pure f)
    (wide : 2 ≤ Fintype.card Q) (linked : LinkedBoxes f m (Fintype.card Q ^ (h+1))) :
    TestedBoxes f m (Fintype.card Q ^ (h+1)) (Fintype.card Q ^ h) := by
  obtain ⟨i,hi⟩ := linked
  let _ : Nonempty (Atom d t) := ⟨i⟩
  refine ⟨i,fun c fits root large => ?_⟩
  obtain ⟨j,k,L,T,ij,ik,jk,off,zero,first,second,away⟩ := hi c fits root large
  refine ⟨j,k,L,T,ij,ik,jk,off,zero,first,second,?_,away⟩
  apply source_test ij ik jk (pure i c fits) zero
  intro r cost
  exact (source_power wide Fintype.card_pos h).trans_lt (first r cost)

def SourceBoxTable (K : Type) [Field K] (d m h p t : ℕ) (a b : Q) : Prop :=
  (∃ c, WideAt d m t c) ∧
  ∃ (g : Atom d t → Ports Q d → K) (s : Atom d t) (v : Atom d t → K), Pure g ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z) ∧
    Rigid g Off ∅ 0 s v ∧
    Thick (combine g v) m (completionBudget (Fintype.card (Atom d t))
      (Fintype.card Q ^ ((p+(h+1))*2+1))) ∧
    TestedBoxes (scaleAtoms g v) m (Fintype.card Q ^ (h+1)) (Fintype.card Q ^ h)

theorem collapse_source_boxes (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ h d W : ℕ, let p := 8*k+1; let m := p+(p*3+(((p+(h+1))*2+1)*12+1)+1)
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ allowance d t < w^p ∧
          ∀ a b : Fin w, SourceBoxTable K d m h p t a b := by
  obtain ⟨k,all⟩ := collapse_rigid_box small
  refine ⟨k,fun h d W hd long => ?_⟩
  obtain ⟨w,t,wide,few,tab⟩ := all (h+1) d (W+1) hd long
  refine ⟨w,t,by omega,few,fun a b => ?_⟩
  obtain ⟨cuts,g,s,v,pure,eq,rigid,many,linked⟩ := tab a b
  refine ⟨cuts,g,s,v,pure,eq,rigid,many,source_boxes (weighted_pure pure v) ?_ linked⟩
  rw [Fintype.card_fin]
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
