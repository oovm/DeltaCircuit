import DeltaCircuitAlgebraicComplexity.ValiantBlockCriterion

/-! Use the least forward cost without any redemptions. Relative to
powers of one target, every basic price inequality survives unchanged. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Pricing
variable {d : ℕ} {K : Type} [Field K] {c r p : ℝ}
  {x y : Format (Arena d) K}

inductive Purchases (d : ℕ) (K : Type) [Field K] (c : ℝ) :
    Rule (Format (Arena d) K) → Prop where
  | base {q} (h : Basic (Arena d) K q) : Purchases d K c q
  | buy {a k} (h : Supply d K c a k) (pos : 0 < k) (z : Format (Arena d) K) :
    Purchases d K c (.scale z (z.pair a) k pos)

def market (d : ℕ) (K : Type) [Field K] (c : ℝ) := {q | Purchases d K c q}

theorem market_extends : Extends (market d K c) := fun _ h => Purchases.base h

theorem market_forward (h : Derives (market d K c) x r) : Forward d K c x r := by
  induction h with
  | @bound a b hb m =>
    change Purchases d K c (.bound a b hb) at m
    cases m with
    | base h => exact .leaf h
  | @scale a b k hk t m _ ih =>
    change Purchases d K c (.scale a b k hk) at m
    cases m with
    | base h =>
      cases h with
      | localMap f => rw [one_mul]; exact ih.map f
    | buy h => exact ih.buy h
  | @add a b y t u m _ _ ih jh =>
    change Purchases d K c (.add a b y) at m
    cases m with
    | base h =>
      cases h with
      | sum => exact .sum ih jh

def PowerFloor (c : ℝ) (x : Format (Arena d) K) (p : ℝ) : Prop :=
  ∀ n : ℕ, ∀ r : ℝ, Expanded c (copies x n) r → p^n ≤ r

theorem PowerFloor.seed (h : PowerFloor c x p) :
    ∃ S : Seed (Arena d) K, (∀ n : ℕ, p^n ≤ S.val (copies x n)) ∧
      ∀ ⦃y k⦄, Supply d K c y k → 0 < k → ∀ z, S.raw z y ≤ k * S.val z := by
  have safe : Safe (market d K c) (oneBox (Arena d) K) := by
    intro r deriv
    simpa only [pow_zero] using h 0 r (market_forward deriv).expand
  refine ⟨market_extends.seed safe,fun n => market_extends.total.lower
    (fun t deriv => h n t (market_forward deriv).expand),?_⟩
  exact fun _ _ buy pos z => market_extends.seed_valid safe _ (Purchases.buy buy pos z)

def PrefixCap (S : Seed (Arena d) K) (x : Format (Arena d) K) (p : ℝ) (n : ℕ) (B : ℝ) :=
  ∀ i ≤ n, S.val (copies x i) ≤ B * p^i

theorem raw_succ (S : Seed (Arena d) K) (x y : Format (Arena d) K) (n : ℕ) :
    S.raw (copies x (n+1)) y = S.raw (copies x n) (y.pair x) := by
  rw [copies, Seed.raw, Seed.raw, S.pair_assoc, S.pair_comm x, S.pair_assoc]

theorem prefix_escape {S : Seed (Arena d) K} (hp : 0 < p) (small : r < 1)
    (C : ℝ) (le : ∀ (n : ℕ) (B : ℝ), PrefixCap S x p n B →
      S.val (copies x n) ≤ (r * B + C) * p^n) :
    ∀ n : ℕ, S.val (copies x n) ≤ (C/(1-r))*p^n := by
  intro n
  let f (i : ℕ) := S.val (copies x i) / p^i
  obtain ⟨j,hj,high⟩ := Finset.exists_max_image (Finset.range (n+1)) f
    ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  have cap : PrefixCap S x p j (f j) := by
    intro i hi
    exact (div_le_iff₀ (pow_pos hp _)).mp (high i (Finset.mem_range.mpr
      (hi.trans_lt (Finset.mem_range.mp hj))))
  have at_top : f j ≤ r * f j + C := (div_le_iff₀ (pow_pos hp _)).mpr (le j _ cap)
  apply (div_le_iff₀ (pow_pos hp _)).mp
  apply (high n (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans
  exact (le_div_iff₀ (by linarith : 0 < 1-r)).mpr (by linarith)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
