import DeltaCircuitAlgebraicComplexity.ValiantSweepReach

/-! Take the connected components of frequent co-occurrences. Only
addresses joining distinct components have to be removed. Every
contributing batch at such an address can charge it to a rare pair. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype Q] {d m n : ℕ} {a b : Q}
  {g : J → Ports Q d → K} {c : J → Side} {r : J → ℕ}

def common (g : J → Ports Q d → K) (i j : J) :=
  univ.filter fun z => Off z ∧ g i z ≠ 0 ∧ g j z ≠ 0

def Frequent (g : J → Ports Q d → K) (n : ℕ) (i j : J) :=
  n < (common g i j).card

theorem frequent_swap {i j : J} (h : Frequent g n i j) : Frequent g n j i := by
  have e : common g j i = common g i j := by
    ext z
    simp only [common,mem_filter,mem_univ,true_and]
    exact and_congr_right fun _ => and_comm
  unfold Frequent
  rwa [e]

abbrev Walk (g : J → Ports Q d → K) (n : ℕ) :=
  Relation.ReflTransGen (Frequent g n)

variable [Fintype J]

def cluster (g : J → Ports Q d → K) (n : ℕ) (i : J) :=
  univ.filter (Walk g n i)

theorem frequent_same {i j : J} (h : Frequent g n i j) :
    cluster g n i = cluster g n j := by
  ext k
  simp only [cluster,mem_filter,mem_univ,true_and]
  exact ⟨fun path => .head (frequent_swap h) path, fun path => .head h path⟩

def bridges (g : J → Ports Q d → K) (n : ℕ) :=
  univ.filter fun z => Off z ∧ ∃ i j, g i z ≠ 0 ∧ g j z ≠ 0 ∧ cluster g n i ≠ cluster g n j

theorem bridge_cost (g : J → Ports Q d → K) (n : ℕ) (i : J) :
    (touched (bridges g n) (g i)).card ≤ Fintype.card J * n := by
  let D := univ.filter fun j => cluster g n i ≠ cluster g n j
  have sub : touched (bridges g n) (g i) ⊆ D.biUnion (common g i) := by
    intro z hz
    obtain ⟨mem,live⟩ := mem_filter.mp hz
    obtain ⟨off,j,k,hj,hk,diff⟩ := (mem_filter.mp mem).2
    by_cases e : cluster g n i = cluster g n j
    · exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,fun h => diff (e.symm.trans h)⟩,
        mem_filter.mpr ⟨mem_univ _,off,live,hk⟩⟩
    · exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩,
        mem_filter.mpr ⟨mem_univ _,off,live,hj⟩⟩
  have small (j) (hj : j ∈ D) : (common g i j).card ≤ n :=
    le_of_not_gt fun high => (mem_filter.mp hj).2 (frequent_same high)
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul D _ n small).trans
    (Nat.mul_le_mul_right _ (card_le_univ D)))

def StrongLink (g : J → Ports Q d → K) (c : J → Side) (n : ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ Cross d (c i) (c j) ∧ Walk g n i j

theorem strong_link (root : ∀ i, c i 0 = true)
    (cost : ∀ j, Separated (fun x y => g j (join (c j) x y)) (r j))
    (large : ∀ j, m ≤ (boundary (c j) d).card)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (hd : m ≤ d)
    (few : (∑ j, r j) + Fintype.card J ^ 2 * n < Fintype.card Q ^ m) :
    StrongLink g c n := by
  have joint (i j) (h : Together g (bridges g n) i j) : cluster g n i = cluster g n j := by
    obtain ⟨z,off,keep,hi,hj⟩ := h
    by_contra ne
    exact keep (mem_filter.mpr ⟨mem_univ _,off,i,j,hi,hj,ne⟩)
  by_contra no
  have compatible (i j) (ne : i ≠ j) (same : cluster g n i = cluster g n j)
      (cross : Cross d (c i) (c j)) : False := by
    have mem : j ∈ cluster g n j := mem_filter.mpr ⟨mem_univ _,.refl⟩
    rw [← same] at mem
    exact no ⟨i,j,ne,cross,(mem_filter.mp mem).2⟩
  have le := partition_bound (cluster g n) joint compatible root cost large eq
    (fun _ hz => (mem_filter.mp hz).2.1) hd
  apply few.not_ge
  apply le.trans
  apply Nat.add_le_add_left
  have cnt := sum_le_card_nsmul univ (fun j => (touched (bridges g n) (g j)).card)
    (Fintype.card J * n) (fun j _ => bridge_cost g n j)
  simpa only [card_univ,smul_eq_mul,sq,Nat.mul_assoc] using cnt

omit [Fintype J] in
theorem walk_survives {E : Finset (Ports Q d)} {i j : J} (h : Walk g n i j)
    (small : E.card ≤ n) : Reach g E i j := by
  induction h with
  | refl => exact .refl
  | @tail k j _ edge ih =>
    have miss : ¬ common g k j ⊆ E := fun sub => (not_le_of_gt edge) ((card_le_card sub).trans small)
    obtain ⟨z,hz,out⟩ := not_subset.mp miss
    obtain ⟨off,hk,hj⟩ := (mem_filter.mp hz).2
    exact .tail ih ⟨z,off,out,hk,hj⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
