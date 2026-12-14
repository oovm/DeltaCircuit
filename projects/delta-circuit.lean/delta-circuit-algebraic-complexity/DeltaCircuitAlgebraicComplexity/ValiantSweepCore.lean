import DeltaCircuitAlgebraicComplexity.ValiantSweepDistant

/-! Choose a subfamily before choosing the cuts. If a split has only
a few genuine cancellations, pay for these addresses and pass to a
smaller subfamily. The diagonal support is subadditive at such a split. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype Q] {d m n : ℕ}
  {g : J → Ports Q d → K} {r : J → ℕ} {S T U : Finset J}

def subtotal (g : J → Ports Q d → K) (S : Finset J) (z : Ports Q d) :=
  ∑ i ∈ S, g i z

def cancels (g : J → Ports Q d → K) (T U : Finset J) :=
  univ.filter fun z => Off z ∧ subtotal g T z ≠ 0 ∧ subtotal g U z ≠ 0 ∧
    subtotal g T z + subtotal g U z = 0

def Tight (g : J → Ports Q d → K) (n : ℕ) (S : Finset J) : Prop :=
  ∀ T U : Finset J, T.Nonempty → U.Nonempty → Disjoint T U → T ∪ U = S →
    n < (cancels g T U).card

def Rich (g : J → Ports Q d → K) (r : J → ℕ) (m : ℕ) (S : Finset J) : Prop :=
  (∑ i ∈ S, r i) * Fintype.card Q ^ (d-m) < (live line (subtotal g S)).card

theorem rich_split (rich : Rich g r m S) (dis : Disjoint T U) (e : T ∪ U = S) :
    Rich g r m T ∨ Rich g r m U := by
  have sub : live line (subtotal g S) ⊆ live line (subtotal g T) ∪ live line (subtotal g U) := by
    intro x hx
    by_contra h
    have zero (A : Finset J) (out : x ∉ live line (subtotal g A)) : subtotal g A (line x) = 0 :=
      by_contra fun ne => out (mem_filter.mpr ⟨mem_univ _,ne⟩)
    have zt := zero T (fun ht => h (mem_union_left _ ht))
    have zu := zero U (fun hu => h (mem_union_right _ hu))
    apply (mem_filter.mp hx).2
    rw [← e,subtotal,sum_union dis]
    exact (congrArg₂ (· + ·) zt zu).trans (zero_add _)
  by_contra! no
  apply rich.not_ge
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [← e,sum_union dis,add_mul]
  exact Nat.add_le_add (le_of_not_gt no.1) (le_of_not_gt no.2)

def Candidate (g : J → Ports Q d → K) (r : J → ℕ) (m n B : ℕ) (S : Finset J) : Prop :=
  Rich g r m S ∧ ∃ E : Finset (Ports Q d), E.card + S.card * n ≤ B ∧
    (∀ z ∈ E, Off z) ∧ ∀ z, Off z → z ∉ E → subtotal g S z = 0

theorem shrink {B : ℕ} (cand : Candidate g r m n B S) (loose : ¬ Tight g n S) :
    ∃ A : Finset J, A.card < S.card ∧ Candidate g r m n B A := by
  unfold Tight at loose
  push Not at loose
  obtain ⟨T,U,ht,hu,dis,e,small⟩ := loose
  obtain ⟨rich,E,cap,off,vanish⟩ := cand
  let F := E ∪ cancels g T U
  have bad (z) (hz : z ∈ F) : Off z :=
    (mem_union.mp hz).elim (off z) (fun h => (mem_filter.mp h).2.1)
  have both (z) (hz : Off z) (out : z ∉ F) : subtotal g T z = 0 ∧ subtotal g U z = 0 := by
    have total := vanish z hz (fun h => out (mem_union_left _ h))
    rw [← e,subtotal,sum_union dis] at total
    change subtotal g T z + subtotal g U z = 0 at total
    by_cases zero : subtotal g T z = 0
    · exact ⟨zero,by simpa [zero] using total⟩
    have nz : subtotal g U z ≠ 0 := fun h => zero (by simpa [h] using total)
    exact False.elim (out (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hz,zero,nz,total⟩)))
  have bound (a : ℕ) (lt : a < S.card) : F.card + a*n ≤ B := by
    have cnt : F.card ≤ E.card + n := (card_union_le _ _).trans (Nat.add_le_add_left small _)
    have le := Nat.mul_le_mul_right n lt
    rw [Nat.succ_mul] at le
    omega
  have size : S.card = T.card + U.card := by rw [← e,card_union_of_disjoint dis]
  have tp := card_pos.mpr ht
  have up := card_pos.mpr hu
  rcases rich_split rich dis e with rt | ru
  · exact ⟨T,by omega,rt,F,bound _ (by omega),bad,fun z hz h => (both z hz h).1⟩
  · exact ⟨U,by omega,ru,F,bound _ (by omega),bad,fun z hz h => (both z hz h).2⟩

theorem core_exists [Fintype J] {B : ℕ} (start : Candidate g r m n B univ) :
    ∃ S, Candidate g r m n B S ∧ Tight g n S := by
  let L := univ.filter (Candidate g r m n B)
  have ne : L.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,start⟩⟩
  obtain ⟨S,hs,least⟩ := L.exists_min_image card ne
  have ok := (mem_filter.mp hs).2
  refine ⟨S,ok,?_⟩
  by_contra loose
  obtain ⟨A,lt,ca⟩ := shrink ok loose
  exact lt.not_ge (least A (mem_filter.mpr ⟨mem_univ _,ca⟩))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
