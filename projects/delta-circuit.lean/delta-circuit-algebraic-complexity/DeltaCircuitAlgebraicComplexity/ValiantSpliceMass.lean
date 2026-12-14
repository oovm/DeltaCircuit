import DeltaCircuitAlgebraicComplexity.ValiantPathSplice

/-! Different batches test different cuts, but their live diagonal sets
must cover the very same legal paths. Far entries are counted only after
all terms inside each batch have been added. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
open Finset Mixed Profile
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype Q] [Fintype J] {a b : Q}
  {d m p : ℕ} {cuts : J → ℕ → Bool} {r : J → ℕ}
  {f : J → Input Q → K}

def view (a b : Q) (d : ℕ) (c : ℕ → Bool) (F : Input Q → K) (x y : PathWord Q d) :=
  F (splice a b c x y)

omit [Fintype Q] in
theorem self_splice (c : ℕ → Bool) (x : PathWord Q d) :
    splice a b c x x = legal a b x := by
  funext i
  simp [splice]

theorem outside_mem {X : Type} [Fintype X] {M : X → X → K} {N : X → Finset X} {x y : X}
    (hy : y ∈ outside M N x) : y ∈ diagonal M ∧ M x y ≠ 0 ∧ y ∉ N x := by
  obtain ⟨vis,away⟩ := mem_sdiff.mp hy
  exact ⟨(mem_filter.mp vis).1,(mem_filter.mp vis).2,away⟩

omit [Fintype Q] in
theorem product_view {I : Type} [Fintype I] {l : List (List ℕ)} {c : ℕ → Bool}
    (a b : Q) (d : ℕ) {terms : I → (ℕ → Var ℕ Q) → K}
    (hf : ∀ i, Factored l (terms i)) (ok : BlockCut.Respects c l) :
    Separated (view a b d c (fun e => ∑ i, terms i (pick e))) (Fintype.card I) := by
  have pieces := Separated.sum
    (F := fun i x y => terms i (pick (splice a b c x y)))
    (fun i => BlockCut.product (picked a b c d) (fun _ => a) (fun _ => a) (hf i) ok)
  rw [mul_one] at pieces
  exact pieces

theorem cover (cuts : J → ℕ → Bool)
    (matchPaths : ∀ x : PathWord Q d, ∑ j, f j (legal a b x) ≠ 0) :
    Fintype.card Q ^ d ≤ ∑ j, (diagonal (view a b d (cuts j) (f j))).card := by
  let D := fun j => diagonal (view a b d (cuts j) (f j))
  have sub : (univ : Finset (PathWord Q d)) ⊆ univ.biUnion D := by
    intro x _
    obtain ⟨j,_,live⟩ := exists_ne_zero_of_sum_ne_zero (matchPaths x)
    refine mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simpa only [view,self_splice] using live
  have le := (card_le_card sub).trans card_biUnion_le
  simpa only [card_univ,PathWord,Fintype.card_fun,Fintype.card_fin] using le

def totalMass (a b : Q) (cuts : J → ℕ → Bool) (S : J → Finset (Fin d))
    (p : ℕ) (f : J → Input Q → K) :=
  ∑ j, mass (view a b d (cuts j) (f j)) (near (S j) p)

theorem combined (S : J → Finset (Fin d)) (size : ∀ j, (S j).card = m)
    (h : ∀ j, Separated (view a b d (cuts j) (f j)) (r j))
    (matchPaths : ∀ x : PathWord Q d, ∑ j, f j (legal a b x) ≠ 0) (p t : ℕ) :
    Fintype.card Q ^ d * (t+1) ≤
      (∑ j, r j) * (m.choose p * Fintype.card Q ^ (d-p) + t) * (t+1) +
        totalMass a b cuts S p f := by
  have le := Nat.mul_le_mul_right (t+1) (cover cuts matchPaths)
  rw [sum_mul] at le
  apply le.trans
  rw [sum_mul,sum_mul,totalMass,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  exact sparse (h j) (near (S j) p) (fun x => by simpa only [size j] using near_card (S j) p x) t

theorem forced (S : J → Finset (Fin d)) (size : ∀ j, (S j).card = m)
    (h : ∀ j, Separated (view a b d (cuts j) (f j)) (r j))
    (matchPaths : ∀ x : PathWord Q d, ∑ j, f j (legal a b x) ≠ 0)
    (hp : p ≤ d) (few : (∑ j, r j) * m.choose p < Fintype.card Q ^ p) :
    0 < totalMass a b cuts S p f := by
  let _ : Nonempty Q := ⟨a⟩
  have lt := Nat.mul_lt_mul_of_pos_right few (pow_pos (Fintype.card_pos (α := Q)) (d-p))
  rw [← pow_add,Nat.add_sub_of_le hp,Nat.mul_assoc] at lt
  have le := combined S size h matchPaths p 0
  simp only [add_zero,zero_add,mul_one] at le
  omega

theorem witness {S : J → Finset (Fin d)} (size : ∀ j, (S j).card = m)
    (sub : ∀ j, S j ⊆ across d (cuts j)) (positive : 0 < totalMass a b cuts S p f) :
    ∃ (j : J) (x y : PathWord Q d), f j (legal a b x) ≠ 0 ∧ f j (legal a b y) ≠ 0 ∧
      f j (splice a b (cuts j) x y) ≠ 0 ∧
      m < (faults d (splice a b (cuts j) x y)).card + p := by
  obtain ⟨j,_,mj⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt positive)
  obtain ⟨x,hx,atx⟩ := exists_ne_zero_of_sum_ne_zero mj
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero atx)
  obtain ⟨dy,nz,away⟩ := outside_mem hy
  refine ⟨j,x,y,?_,?_,nz,?_⟩
  · simpa only [view,self_splice] using (mem_filter.mp hx).2
  · simpa only [view,self_splice] using (mem_filter.mp dy).2
  · rw [← size j]
    exact far (sub j) a b away

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
