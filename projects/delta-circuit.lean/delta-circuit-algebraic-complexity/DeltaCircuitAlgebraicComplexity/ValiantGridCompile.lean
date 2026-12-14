import DeltaCircuitAlgebraicComplexity.ValiantGridOrder

/-! Compile one-pass local tables into a branching run on the actual grid
variables. Each term pays for two atomic extensions and one addition. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
open MvPolynomial Finset Matrix

variable {n : ℕ} {K R : Type} [Field K] [Fintype R] [DecidableEq R]

abbrev Poly (n : ℕ) (K : Type) [Field K] := MvPolynomial (Variables n) K
abbrev Letter := Port → Bool

def advance (w : Steps n R K) (v : Vertex n) (p : R → Poly n K) (i : R) : Poly n K :=
  ∑ t : R × Letter, p t.1 * C (w v t.2 i t.1) * X (v,t.2)

def compiled (w : Steps n R K) (b : R) : List (Vertex n) → R → Poly n K
  | [] => fun i => if i = b then 1 else 0
  | v::l => advance w v (compiled w b l)

theorem compiled_read (w : Steps n R K) (b : R) (l : List (Vertex n)) (z : Record n) (i : R) :
    eval (light K z) (compiled w b l i) = scan w l z i b := by
  induction l generalizing i with
  | nil => simp [compiled,scan,Matrix.one_apply,apply_ite]
  | cons v l ih =>
    rw [compiled,advance,map_sum,Fintype.sum_prod_type]
    have unfold_scan : scan w (v::l) z = w v (z v) * scan w l z := by simp [scan]
    rw [unfold_scan,Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    simp [light,ih,mul_comm]

variable {S : Pool (Variables n) K} {d : ℕ}

omit [Fintype R] [DecidableEq R] in
private theorem coordinate (run : Path.Run S d) (w : Steps n R K) (v : Vertex n)
    (p : R → Poly n K) (hp : ∀ i, p i ∈ S) (i : R) (A : Finset (R × Letter)) :
    ∃ T, Path.Run T (d+A.card*3) ∧ S ⊆ T ∧
      (∑ t ∈ A, p t.1 * C (w v t.2 i t.1) * X (v,t.2)) ∈ T := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [card_empty,Nat.zero_mul,Nat.add_zero,sum_empty]
    exact ⟨S,run,Set.Subset.rfl,Path.available run (.inl ⟨0,by simp⟩)⟩
  | @insert t A ht ih =>
    obtain ⟨T,rt,st,out⟩ := ih
    have c : Atom (C (w v t.2 i t.1) : Poly n K) := .inl ⟨_,rfl⟩
    have x : Atom (X (v,t.2) : Poly n K) := .inr ⟨_,rfl⟩
    have u := rt.extend (Step.mul (st (hp t.1)) (Path.available rt c) (.inr c))
    have q := u.extend (Step.mul (Set.mem_insert ..) (Path.available u x) (.inr x))
    have r := q.extend (Step.add (Set.mem_insert ..)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ out)))
    rw [sum_insert ht,card_insert_of_notMem ht,Nat.succ_mul,← Nat.add_assoc]
    exact ⟨_,r,((st.trans (Set.subset_insert ..)).trans (Set.subset_insert ..)).trans
      (Set.subset_insert ..),Set.mem_insert ..⟩

omit [DecidableEq R] in
private theorem vector (run : Path.Run S d) (w : Steps n R K) (v : Vertex n)
    (p : R → Poly n K) (hp : ∀ i, p i ∈ S) (B : Finset R) :
    ∃ T, Path.Run T (d+B.card*(Fintype.card R*48)) ∧ S ⊆ T ∧
      ∀ i ∈ B, advance w v p i ∈ T := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨S,by simpa using run,Set.Subset.rfl,by simp⟩
  | @insert i B hi ih =>
    obtain ⟨T,rt,st,out⟩ := ih
    obtain ⟨U,ru,tu,h⟩ := coordinate rt w v p (fun j => st (hp j)) i univ
    rw [card_univ,Fintype.card_prod,show Fintype.card Letter = 16 by simp [Letter,Port],
      Nat.mul_assoc] at ru
    rw [card_insert_of_notMem hi,Nat.succ_mul,← Nat.add_assoc]
    refine ⟨U,ru,st.trans tu,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|old
    · exact h
    · exact tu (out _ old)

theorem compiled_cost (w : Steps n R K) (b : R) (l : List (Vertex n)) (a : R) :
    Computes .branch (compiled w b l a) (l.length * (Fintype.card R * (Fintype.card R * 48))) := by
  suffices ∃ T, Path.Run T (l.length * (Fintype.card R * (Fintype.card R * 48))) ∧
      ∀ i, compiled w b l i ∈ T by
    obtain ⟨T,r,h⟩ := this
    exact ⟨T,_,r,h a,le_rfl⟩
  induction l with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    refine ⟨_,.initial,fun i => ?_⟩
    change Atom (if i = b then (1 : Poly n K) else 0)
    split
    · exact Or.inl ⟨1,by simp⟩
    · exact Or.inl ⟨0,by simp⟩
  | cons v l ih =>
    obtain ⟨T,r,h⟩ := ih
    obtain ⟨U,u,_,out⟩ := vector r w v _ h univ
    rw [card_univ] at u
    rw [List.length_cons,Nat.succ_mul]
    exact ⟨U,u,fun i => out i (mem_univ _)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
