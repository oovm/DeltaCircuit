import DeltaCircuitInteractive.PCPComposition

namespace DeltaCircuit.Interactive.PCP.Hadamard.Composition

open BLR Finset

variable {A R : Type} {d n m k : ℕ} [Fintype R]

theorem address_count (A R : Type) [Fintype A] [Fintype R] (d : ℕ) :
    Fintype.card (Address A R d) = Fintype.card A + Fintype.card R * 2^d := by
  simp only [Address, Fintype.card_sum, Fintype.card_prod, Cube, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]

theorem tape_count (R : Type) [Fintype R] (d n m k : ℕ) :
    Fintype.card (Tapes R d n m k) = Fintype.card R * k * 2^(m+n+n+d+d) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, System.tapes, Nat.mul_assoc]

theorem complete (A R : Type) [Fintype R] (d n m k : ℕ) :
    (nine A R d n m k).verifier.Complete Fits (Fintype.card (Tapes R d n m k)) := by
  intro B fits
  obtain ⟨p, ok⟩ := perfect B fits
  exact ⟨p, ((Verifier.accepted_all_iff _ _ _).mpr ok).ge⟩

/-- A lower bound a/b on the average fraction of ports that must
change, with the same global word used at every block. -/
def Robust (a b : ℕ) (B : R → Block A d n m k) : Prop :=
  ∀ w, a * (Fintype.card R * k) ≤ b * ∑ r, (B r).loss w

variable (B : R → Block A d n m k)

theorem robust_reject {a b : ℕ} (far : Robust a b B) (p : Address A R d → Bool) :
    a * Fintype.card (Tapes R d n m k) ≤
      (24*b) * (nine A R d n m k).verifier.rejected B p := by
  let N := Fintype.card (System.Tapes d n m)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  calc
    _ = a * (Fintype.card R * k) * N := by unfold N; ring
    _ ≤ (b * ∑ r, (B r).loss (shared p)) * N := Nat.mul_le_mul_right _ (far (shared p))
    _ = b * ((∑ r, (B r).loss (shared p)) * N) := Nat.mul_assoc _ _ _
    _ ≤ b * (24 * (nine A R d n m k).verifier.rejected B p) :=
      Nat.mul_le_mul_left _ (distance_bound B p)
    _ = _ := by ring

theorem robust_sound (A R : Type) [Fintype R] (d n m k a b : ℕ) (hb : 0 < b) :
    (nine A R d n m k).verifier.Sound (Robust a b)
      ((24*b-a) * Fintype.card (Tapes R d n m k) / (24*b)) := by
  intro D far p
  have hit := robust_reject D far p
  have part := (nine A R d n m k).verifier.partition D p
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 24*b)).mpr
  rw [Nat.sub_mul, Nat.mul_comm _ (24*b)]
  have eq := congrArg (fun z => 24*b*z) part
  rw [Nat.mul_add] at eq
  omega

/-- Nonempty port lists are necessary: otherwise no test is sampled. -/
theorem perfect_iff (hk : 0 < k) :
    Fits B ↔ ∃ p, ∀ s, (nine A R d n m k).verifier.accept B s p = true := by
  refine ⟨perfect B, ?_⟩
  rintro ⟨p, ok⟩
  have zero : (nine A R d n m k).verifier.rejected B p = 0 := by
    simp [Verifier.rejected, ok]
  have bound := distance_bound B p
  rw [zero, Nat.mul_zero, System.tapes] at bound
  have all : ∑ r, (B r).loss (shared p) = 0 :=
    (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero bound)).resolve_right (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  have each := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp all
  exact ⟨shared p, fun r => ((B r).loss_zero_iff _ hk).mp (each r (mem_univ _))⟩

end DeltaCircuit.Interactive.PCP.Hadamard.Composition
