import DeltaCircuitAlgebraicComplexity.ValiantSweepBatchLeak

/-! At the ordinary formula scale, the total residual occurrences
exceed one full path space for every possible ordered pair of groups. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live EdgeProbe
open scoped Classical

variable {N G w p L b m E q n loss : ℕ}

theorem leak_arithmetic (hN : 0 < N) (hb : 0 < b)
    (gap : 3 * G * b * (3*b^2) < q^m) (small : 3 * G * loss ≤ N)
    (bound : ∀ t : ℕ, q^m * N * (t+1) ≤
      G * (N*b*(1+t)*(t+1) + q^m*loss*(t+1)) + q^m * E) :
    b^2 * N < E := by
  let T := 3*b^2
  have pos : 0 < T := Nat.mul_pos (by decide) (pow_pos hb _)
  have h := bound (T-1)
  rw [Nat.sub_add_cancel pos,show 1+(T-1) = T by omega] at h
  have strict : 3*(G*(N*b*T*T)) < q^m*N*T := by
    calc
      _ = 3*G*b*T*N*T := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right gap hN) pos
  have le : 3*(G*(q^m*loss*T)) ≤ q^m*N*T := by
    calc
      _ = q^m*(3*G*loss)*T := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)
  rw [mul_add G] at h
  have high : q^m * N * T < 3 * (q^m * E) := by omega
  apply Nat.lt_of_mul_lt_mul_left (a := 3 * q^m)
  calc
    _ = q^m * N * T := by unfold T; ring
    _ < _ := high.trans_eq (by ring)

theorem leak_gap (pos : 1 ≤ L) (wide : 13 ≤ w) (fit : w < q^(2*L))
    (two : 2 ≤ q) (few : G ≤ w^p) :
    3 * G * w^p * (3*(w^p)^2) < q ^ mergeWidth p L := by
  have ex : 2*L*(4*p+1) ≤ mergeWidth p L := by
    unfold mergeWidth groupExponent
    have eq : L = (L-1) + 1 := by omega
    have h : 2*L*(4*p+1) = 2*((L-1)+1)*(4*p+1) := by rw [← eq]
    rw [h]
    have k : (p+p)*L = (p+p)*((L-1)+1) := by rw [← eq]
    rw [k]
    nlinarith [Nat.zero_le (p*(L-1))]
  calc
    _ ≤ 3 * w^p * w^p * (3*(w^p)^2) := by gcongr
    _ = 9 * w^(4*p) := by rw [mul_comm 4 p,pow_mul]; ring
    _ < w * w^(4*p) := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
    _ = w^(4*p+1) := by rw [pow_succ,mul_comm]
    _ ≤ (q^(2*L))^(4*p+1) := Nat.pow_le_pow_left fit.le _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) ex

theorem leak_loss (pos : 1 ≤ L) (wide : 13 ≤ w) (few : G ≤ w^p) (cap : G*n ≤ w^p)
    {d : ℕ} (hd : mergeWidth p L ≤ d) :
    3 * G * (2 * twoCost (G*n) (w^p) * w^(d-mergeWidth p L)) ≤ w^d := by
  have big : p ≤ groupExponent p p L := by
    have le := Nat.mul_le_mul_left (p+p) pos
    rw [mul_one] at le
    unfold groupExponent
    omega
  have h : 3*G*(2*twoCost (G*n) (w^p)) ≤ w ^ mergeWidth p L := by
    calc
      _ = G * twoCost (G*n) (w^p) * 6 := by ring
      _ ≤ G * (w^p + twoCost (w^p) (w^p)) * w :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ ((twoCost_mono cap le_rfl).trans
          (Nat.le_add_left _ _))) (by omega)
      _ ≤ w^(p*5+p*2+1) * w := Nat.mul_le_mul_right _ (common_gap wide few p).le
      _ ≤ _ := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by omega) (by unfold mergeWidth; omega)
  rw [← mul_assoc (3*G)]
  exact (Nat.mul_le_mul_right _ h).trans_eq (by rw [← pow_add,Nat.add_sub_of_le hd])

variable {J I W K : Type} [Field K] [Fintype W] [Fintype J] [Fintype I] [DecidableEq I]
  {d : ℕ} {f : J → Ports W d → K} {l : J → J} {a y : W}

def LocalCover (f : J → Ports W d → K) (S : Finset J) (m b L : ℕ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (cuts : R → Cut), (∀ k, Route d m (cuts k)) ∧
    (∀ i, (active d cuts i).card ≤ L) ∧ ∀ i ∈ S, ∃ k, ¬ Unfillable (f i) (cuts k) b

theorem cross_batch_leak
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (hd : mergeWidth p L ≤ d)
    (pos : 1 ≤ L) (wide : 13 ≤ Fintype.card W) (room : 2^L ≤ Fintype.card W)
    (few : Fintype.card J ≤ Fintype.card W ^ p) (cap : Fintype.card J*n ≤ Fintype.card W ^ p)
    (tag : ↥(occupied l) → I)
    (low : ∀ k, LocalCover (original f l) (univ.filter fun i => tag i = k)
      (mergeWidth p L) (Fintype.card W^p) L) :
    (Fintype.card W^p)^2 * Fintype.card W^d <
      ∑ k, (wrongEntries (subtotal (original f l) (univ.filter fun i => tag i = k))).card := by
  obtain ⟨q,two,fits,top⟩ := packed_alphabet pos room
  have menu (k) : Menu (original f l) (univ.filter fun i => tag i = k)
      (mergeWidth p L) (Fintype.card W^p) q := by
    obtain ⟨R,iR,cuts,large,load,cheap⟩ := low k
    exact ⟨R,iR,cuts,large,fun i =>
      (Nat.pow_le_pow_right (by omega : 0 < q) (load i)).trans fits,cheap⟩
  exact leak_arithmetic (pow_pos (by omega) _) (pow_pos (by omega) _)
    (leak_gap pos wide top two few) (leak_loss pos wide few cap hd)
    (partition_leak eq ok cap (by omega : 0 < q) tag menu)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
