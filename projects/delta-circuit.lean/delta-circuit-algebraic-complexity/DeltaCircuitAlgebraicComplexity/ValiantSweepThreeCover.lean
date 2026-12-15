import DeltaCircuitAlgebraicComplexity.ValiantSweepThreeGroups

/-! Charge each summand only once. No distinctness, non-cancellation,
or uniqueness of the chosen direction is required within any group. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] {d m n r s t : ℕ} {c e : Side}
  {f : J → Ports Q d → K} {a b : Q}

def ThreeRead (c e : Side) (n : ℕ) (F : Ports Q d → K) :=
  Readable e n F ∨ Readable c n F ∨ Readable (turnCut c e) n F

theorem collect_costs (S : Finset J) {cost : J → ℕ} (low : ∀ i ∈ S, ThreeRead c e (cost i) (f i)) :
    ∃ (A B C : Ports Q d → K) (u v w : ℕ), u + v + w ≤ ∑ i ∈ S, cost i ∧
      Separated (cutTable e A) u ∧ Separated (cutTable c B) v ∧
      Separated (cutTable (turnCut c e) C) w ∧ A + B + C = subtotal f S := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,0,0,0,0,0,by simp,Separated.zero,Separated.zero,Separated.zero,?_⟩
    funext z
    simp [subtotal]
  | @insert i S fresh ih =>
    obtain ⟨A,B,C,u,v,w,cap,ca,cb,cc,eq⟩ := ih (fun j hj => low j (mem_insert_of_mem hj))
    have split : subtotal f (insert i S) = f i + (A+B+C) := by
      rw [eq]
      funext z
      simp [subtotal,fresh]
    rw [split,sum_insert fresh]
    rcases low i (mem_insert_self ..) with ⟨k,le,rep⟩ | ⟨k,le,rep⟩ | ⟨k,le,rep⟩
    · exact ⟨f i + A,B,C,k+u,v,w,by omega,rep.add ca,cb,cc,by abel⟩
    · exact ⟨A,f i + B,C,u,k+v,w,by omega,ca,rep.add cb,cc,by abel⟩
    · exact ⟨A,B,f i + C,u,v,k+w,by omega,ca,cb,rep.add cc,by abel⟩

theorem collect_three (S : Finset J) (low : ∀ i ∈ S, ThreeRead c e n (f i)) :
    ∃ (A B C : Ports Q d → K) (u v w : ℕ), u + v + w ≤ S.card * n ∧
      Separated (cutTable e A) u ∧ Separated (cutTable c B) v ∧
      Separated (cutTable (turnCut c e) C) w ∧ A + B + C = subtotal f S := by
  simpa only [sum_const,smul_eq_mul] using collect_costs S (cost := fun _ => n) low

theorem three_cost_cap (pos : 1 ≤ n) (cap : r+s+t ≤ n) :
    threeCost r s t ≤ 50 * n^8 := by
  have a : cleanCost r ≤ (2*n)*(2*n) := by
    unfold cleanCost
    exact Nat.mul_le_mul (by omega) (by omega)
  have b' : cleanCost t ≤ (2*n)*(2*n) := by
    unfold cleanCost
    exact Nat.mul_le_mul (by omega) (by omega)
  have fourth : n ≤ n*(n*n*n) := by
    have h := Nat.pow_le_pow_right pos (show 1 ≤ 4 by decide)
    simpa only [pow_one,show n^4 = n*(n*n*n) by ring] using h
  have eighth : n ≤ n^8 := by simpa using Nat.pow_le_pow_right pos (show 1 ≤ 8 by decide)
  have l : r*(r*(s+t)*(s+t)) ≤ n*(n*n*n) := by
    have hr : r ≤ n := by omega
    have ht : s+t ≤ n := by omega
    gcongr
  have k : t*(t*(s+r)*(s+r)) ≤ n*(n*n*n) := by
    have ht : t ≤ n := by omega
    have hr : s+r ≤ n := by omega
    gcongr
  unfold threeCost
  calc
    _ ≤ ((2*n)*(2*n))*((2*n)*(2*n)) * (n*(n*n*n) + n*(n*n*n) + n*(n*n*n)) + 2*n^8 :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul a b')
        (Nat.add_le_add (Nat.add_le_add l (by omega)) k)) (by omega)
    _ = _ := by ring

variable [Fintype Q] [Fintype J]

theorem three_sum_bound {cost : J → ℕ} (root : c 0 = true)
    (mid : m ≤ (boundary c d).card) (left : m ≤ (boundary e d).card)
    (right : m ≤ (boundary (turnCut c e) d).card) (hd : m ≤ d)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, f i z)
    (low : ∀ i, ThreeRead c e (cost i) (f i)) :
    Fintype.card Q ^ m ≤ 50 * (∑ i, cost i)^8 := by
  obtain ⟨A,B,C,u,v,w,cap,ca,cb,cc,rep⟩ := collect_costs univ (cost := cost) (fun i _ => low i)
  have value (z) : (A+B+C) z = if z.1 = z.2 then 1 else 0 := by
    rw [rep,subtotal,← eq,diagonal_input]
  have quiet (z) (off : Off z) : A z + B z + C z = 0 := (value z).trans (ite_eq_right off)
  have cnt := three_groups a root mid left right ca cb cc quiet
  have full : live line (A+B+C) = (univ : Finset (PathWord Q d)) := by
    apply eq_univ_of_forall
    intro x
    exact mem_filter.mpr ⟨mem_univ _,by rw [value]; simp [line]⟩
  rw [full,card_univ,Fintype.card_fun,Fintype.card_fin] at cnt
  let _ : Nonempty Q := ⟨a⟩
  have gap : Fintype.card Q ^ m ≤ threeCost u v w := by
    apply le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α := Q)) (d-m))
    rw [← pow_add,Nat.add_sub_of_le hd]
    exact cnt
  by_cases pos : 1 ≤ ∑ i, cost i
  · exact gap.trans (three_cost_cap pos cap)
  have zu : u = 0 := by omega
  have zv : v = 0 := by omega
  have zw : w = 0 := by omega
  exact gap.trans (by simp [threeCost,zu,zv,zw])

theorem three_cover_bound (root : c 0 = true)
    (mid : m ≤ (boundary c d).card) (left : m ≤ (boundary e d).card)
    (right : m ≤ (boundary (turnCut c e) d).card) (hd : m ≤ d)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, f i z)
    (low : ∀ i, ThreeRead c e n (f i)) :
    Fintype.card Q ^ m ≤ 50 * (Fintype.card J * n)^8 := by
  simpa only [sum_const,smul_eq_mul,card_univ] using
    three_sum_bound (cost := fun _ => n) root mid left right hd eq low

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
