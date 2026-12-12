import DeltaCircuitQueryComplexity.AddressStrategy
import DeltaCircuitQueryComplexity.FlattenProbes

namespace DeltaCircuit.QueryComplexity

open DeltaCircuit.Budget DeltaCircuit.Probe

namespace Address

variable {n : ℕ} {Q : Type} {answer : Q → Input n → Bool}

theorem adaptive_iff (C : Coordinates answer) (stable : Stable answer shift) (b : ℕ) :
    Computes answer lookup b ↔ n+1 ≤ b := by
  constructor
  · intro ok
    have lower := fixed_lower stable (flatten ok)
    by_contra! h
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ n by omega)
    have h₂ : 0 < 2^b := Nat.pow_pos (by decide)
    omega
  · intro le
    obtain ⟨h, k, run, done, cost⟩ := adaptive_upper C
    exact ⟨h, k, run, done, cost.trans le⟩

theorem strict (C : Coordinates answer) (stable : Stable answer shift)
    {b : ℕ} (lo : n+1 ≤ b) (hi : b < n + 2^n) :
    {f | Fixed answer f b} ⊂ {f | Computes answer f b} := by
  refine ⟨fun _ h => Fixed.adaptive h, ?_⟩
  intro back
  have h : Fixed answer lookup b := back (show Computes answer lookup b from
    (adaptive_iff C stable b).mpr lo)
  exact (Nat.not_le_of_lt hi) ((fixed_iff C stable b).mp h)

/-- All Boolean affine forms, expressed by base-independent differences. -/
abbrev Affine (n : ℕ) := {p : Input n → Bool //
  ∀ δ x y, (p (shift δ x) != p x) = (p (shift δ y) != p y)}

def askAffine (p : Affine n) (x : Input n) := p.val x

theorem affine_stable (n : ℕ) : Stable (@askAffine n) shift := by
  intro p x y same δ
  have h := p.property δ x y
  unfold askAffine at *
  rw [same] at h
  have cancel (u v z : Bool) (eq : (u != z) = (v != z)) : u = v := by
    cases u <;> cases v <;> cases z <;> first | rfl | contradiction
  exact cancel _ _ _ h

private theorem bit_change (a b c : Bool) :
    ((a != c) != a) = ((b != c) != b) := by
  cases a <;> cases b <;> cases c <;> rfl

def affine_coordinates (n : ℕ) : Coordinates (@askAffine n) where
  addr i := ⟨fun x => x.1 i, fun δ x y => bit_change (x.1 i) (y.1 i) (δ.1 i)⟩
  cell j := ⟨fun x => x.2 j, fun δ x y => bit_change (x.2 j) (y.2 j) (δ.2 j)⟩
  readAddr _ _ := rfl
  readCell _ _ := rfl

theorem affine_separation (n : ℕ) (hn : 0 < n) :
    {f | Fixed (@askAffine n) f (n+1)} ⊂ {f | Computes (@askAffine n) f (n+1)} := by
  have h : 1 < 2^n := by simpa using (Nat.pow_lt_pow_right (by decide : 1 < 2) hn)
  exact strict (affine_coordinates n) (affine_stable n) le_rfl (by omega)

end Address

end DeltaCircuit.QueryComplexity
