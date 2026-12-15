import DeltaCircuitAlgebraicComplexity.ValiantSweepPackedIncidence
import DeltaCircuitAlgebraicComplexity.ValiantSweepPackedSavings

/-! The subtotal need not vanish on wrong inputs. Its actual remaining
support, counted after cancellation, pays for the excess diagonal. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live EdgeProbe
open scoped Classical

variable {X R J Q W K : Type} [Field K] [Fintype X] [Fintype W] [Fintype R]
  [Fintype J] [Fintype Q] {d q m : ℕ} {g : R → Cut} {f : J → Ports W d → K}
  {r : J → ℕ} {c : J → Side}

theorem translated_diagonal (F : Ports W d → K) (sample : X → PathWord W d)
    (p : PathWord W d → Names W d)
    (reg : ∀ z : PathWord W d, Function.Bijective (fun s => fun i => p s i (z i))) :
    ∑ s, (live (line ∘ sample) (F ∘ renamePorts (p s))).card =
      Fintype.card X * (live line F).card := by
  let hit := fun z : PathWord W d => if F (line z) ≠ 0 then (1 : ℕ) else 0
  have column (x : X) :
      ∑ s, hit (fun i => p s i (sample x i)) = (live line F).card := by
    refine (Equiv.sum_comp (Equiv.ofBijective _ (reg (sample x))) hit).trans ?_
    simp only [hit,← sum_filter,sum_const,smul_eq_mul,mul_one,live]
  have row (s : PathWord W d) :
      (live (line ∘ sample) (F ∘ renamePorts (p s))).card =
        ∑ x, hit (fun i => p s i (sample x i)) := by
    simp only [hit,← sum_filter,sum_const,smul_eq_mul,mul_one]
    rfl
  rw [sum_congr rfl fun s _ => row s,sum_comm]
  simp only [column,sum_const,card_univ,smul_eq_mul]

theorem packed_leak (a : W) {enc : ℕ → (R → Q) → W}
    (faith : Faithful d g enc) (u : Q) (cost : ∀ i, Readable (c i) (r i) (f i)) (t : ℕ) :
    let F := fun z => ∑ i, f i z
    let B := Fintype.card Q ^ width d g
    B * (live line F).card * (t+1) ≤
      Fintype.card W ^ d * ((∑ i, r i * Fintype.card Q ^ expense d g (c i)) * (1+t) * (t+1)) +
      B * (wrongEntries F).card := by
  intro F B
  obtain ⟨p,reg⟩ := regular_names a d
  let M := fun s (x y : Bundle Q d g) => F (renamePorts (p s) (packed enc u x y))
  let Rk := fun i => r i * Fintype.card Q ^ expense d g (c i)
  have one (s : PathWord W d) :
      (live (line ∘ sampleWord (g := g) enc u) (F ∘ renamePorts (p s))).card * (t+1) ≤
        (∑ i, Rk i) * (1+t) * (t+1) + (offPairs (M s)).card := by
    choose k le h using fun i => rename_read (p s) (cost i)
    let A := fun i (x y : Bundle Q d g) => f i (renamePorts (p s) (packed enc u x y))
    have sep (S : Finset J) : Separated (fun x y => ∑ i ∈ S, A i x y)
        (∑ i ∈ S, k i * Fintype.card Q ^ expense d g (c i)) := by
      induction S using Finset.induction_on with
      | empty => simpa using (Separated.zero (X := Bundle Q d g) (Y := Bundle Q d g) (K := K))
      | @insert i S hi ih =>
        simpa only [sum_insert hi,A,Function.comp_apply] using (packed_read enc u g (h i)).add ih
    have estimate := Live.sparse (F := M s) (sep univ) (fun x => {x}) (n := 1) (by simp) t
    have diag : Live.diagonal (M s) =
        live (line ∘ sampleWord (g := g) enc u) (F ∘ renamePorts (p s)) := by
      simp only [Live.diagonal,M,packed_line,live,Function.comp_apply]
    rw [diag] at estimate
    exact estimate.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (sum_le_sum fun i _ => Nat.mul_le_mul_right _ (le i)))) (mass_offPairs _))
  have all := sum_le_sum (s := univ) fun s _ => one s
  rw [← sum_mul,translated_diagonal _ _ p reg,sum_add_distrib,sum_const,card_univ,smul_eq_mul,
    Fintype.card_fun,Fintype.card_fin] at all
  unfold B
  rw [← bundle_card]
  exact all.trans (Nat.add_le_add_left (packed_incidence faith u F p reg) _)

theorem sparse_leak (a : W) (pos : 0 < q) (cuts : R → Cut)
    (room : ∀ i, q ^ (active d cuts i).card ≤ Fintype.card W)
    (wide : ∀ k, m ≤ (boundary (cuts k) d).card)
    (low : ∀ j, ∃ k, Readable (cuts k) (r j) (f j)) (t : ℕ) :
    let F := fun z => ∑ i, f i z
    q ^ m * (live line F).card * (t+1) ≤
      Fintype.card W ^ d * (∑ i, r i) * (1+t) * (t+1) + q ^ m * (wrongEntries F).card := by
  intro F
  obtain ⟨s,hs⟩ := signs d cuts
  let g := fun k => turn (cuts k) (s k)
  have fit (i : ℕ) : Fintype.card (Fin q) ^ (active d g i).card ≤ Fintype.card W := by
    simpa only [Fintype.card_fin,g,active,turn_boundary] using room i
  obtain ⟨enc,faith⟩ := encode fit
  choose k hk using low
  have cost (j : J) : Readable (g (k j)) (r j) (f j) := orient_read _ (hk j)
  have bound := packed_leak a faith (⟨0,pos⟩ : Fin q) cost t
  dsimp only at bound
  rw [Fintype.card_fin] at bound
  let B := q ^ width d g
  let C := fun j => q ^ expense d g (g (k j))
  have save (j : J) : q ^ m * C j ≤ B := by
    unfold C B
    rw [← pow_add,Nat.add_comm]
    exact Nat.pow_le_pow_right pos ((Nat.add_le_add_left (wide (k j)) _).trans (hs (k j)))
  have limit : q^m * (∑ j, r j * C j) ≤ B * ∑ j, r j := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro j _
    rw [mul_left_comm,mul_comm B]
    exact Nat.mul_le_mul_left _ (save j)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pos (width d g))
  let D := (live line F).card
  let E := (wrongEntries F).card
  let N := Fintype.card W ^ d
  calc
    _ = q^m * (B * D * (t+1)) := by unfold B D; ring
    _ ≤ q^m * (N * ((∑ j, r j * C j) * (1+t) * (t+1)) + B * E) :=
      Nat.mul_le_mul_left _ bound
    _ = N * (q^m * (∑ j, r j * C j)) * (1+t) * (t+1) + q^m * (B * E) := by ring
    _ ≤ N * (B * ∑ j, r j) * (1+t) * (t+1) + q^m * (B * E) := by gcongr
    _ = _ := by unfold N E B; ring

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
