import DeltaCircuitAlgebraicComplexity.ValiantSpliceAddresses

/-! Choose the row threshold from the actual rank budget. This gives a
quadratic count before forgetting the unobserved edge states. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
open Finset
open scoped Classical

theorem quadratic {N R B H : ℕ} (pos : 0 < R) (small : 4*R*B ≤ N)
    (h : ∀ t : ℕ, N*(t+1) ≤ R*(B+t)*(t+1)+H) :
    N*N ≤ 8*R*H := by
  let t := N / (4*R)
  have le : 4*R*t ≤ N := Nat.mul_div_le N (4*R)
  have lt : N < 4*R*(t+1) := by
    rw [Nat.mul_comm (4*R)]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*R)).mp (Nat.lt_succ_self t)
  have half : 2*(R*(B+t)) ≤ N := by nlinarith only [small,le]
  have twice := Nat.mul_le_mul_right (t+1) half
  have bound : N*(t+1) ≤ 2*H := by nlinarith only [twice,h t]
  calc
    _ ≤ N*(4*R*(t+1)) := Nat.mul_le_mul_left _ lt.le
    _ = 4*R*(N*(t+1)) := by ring
    _ ≤ 4*R*(2*H) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring

variable {J Q K : Type} [Field K] [Fintype Q] [Fintype J] {a b : Q}
  {d m p : ℕ} {cuts : J → ℕ → Bool} {r : J → ℕ} {f : J → Input Q → K}

theorem dense (wide : ∀ i, m ≤ (across d (cuts i)).card)
    (h : ∀ i, Separated (view a b d (cuts i) (f i)) (r i))
    (eq : ∀ e, target K (List.range (d+1)) a b e = ∑ j, f j e)
    (hp : p ≤ m) (hd : m ≤ d) (pos : 0 < ∑ i, r i)
    (small : 4*(∑ i, r i)*m.choose p ≤ Fintype.card Q ^ p) :
    Fintype.card Q ^ (d+m) ≤
      8*(∑ i, r i)*Fintype.card J*(addresses a b d m p cuts f).card := by
  let _ : Nonempty Q := ⟨a⟩
  have budget := Nat.mul_le_mul_right (Fintype.card Q ^ (d-p)) small
  rw [← pow_add,Nat.add_sub_of_le (hp.trans hd),Nat.mul_assoc (4*(∑ i, r i))] at budget
  have total := quadratic pos budget (address_count wide h eq hp)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α := Q)) (d-m))
  rw [← pow_add,show d+m+(d-m) = d+d by omega,pow_add]
  exact total.trans (le_of_eq (by ring))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
