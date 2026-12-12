import DeltaCircuitAlgebraicComplexity.ValiantTensorPriceRules

/-! On a fixed grid the only obstruction is a finite derivation of the
unit at cost strictly less than one. The scale is fixed before the tree. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions Pricing Set

variable {d : ℕ} {K : Type} [Field K] {c : ℝ}

inductive Allowed (d : ℕ) (K : Type) [Field K] (c : ℝ) :
    Rule (Format (Arena d) K) → Prop where
  | base {q} (h : Basic (Arena d) K q) : Allowed d K c q
  | edge (e : Fin d) (z : Format (Arena d) K) :
    Allowed d K c (.scale (z.pair (signal K (0 : Grid d)
      (fun i : Site d => i = .inr (e,false) ∨ i = .inr (e,true)))) z
        (Real.exp (2/c))⁻¹ (inv_pos.mpr (Real.exp_pos _)))
  | diagonal (g : Grid d) (s : Profile ℕ) (fits : ∀ i ∈ s.slots, i ≤ d)
      (z : Format (Arena d) K) :
    Allowed d K c (.scale z (z.pair (signal K g (members d s)))
      (Real.exp (stepSize d * width d (read g) s / c)) (Real.exp_pos _))
  | link (g : Grid d) (p : Port d) (z : Format (Arena d) K) :
    Allowed d K c (.scale z (z.pair (signal K g
      (fun i : Site d => i = .inl (endpoint p) ∨ i = .inr p)))
      (Real.exp (lengthAt d (read g) (stepSize d) p / c)) (Real.exp_pos _))

def rules (d : ℕ) (K : Type) [Field K] (c : ℝ) : Set (Rule (Format (Arena d) K)) :=
  {q | Allowed d K c q}

theorem extends_rules : Extends (rules d K c) := fun _ h => Allowed.base h

theorem tests_iff_rules (S : Seed (Arena d) K) :
    SeedTests S c ↔ ∀ q ∈ rules d K c, Rule.holds S.val q := by
  constructor
  · intro t q h
    change Allowed d K c q at h
    cases h with
    | base h => exact h.valid S
    | edge e z => exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr (t.edge e z)
    | diagonal g s fits z => exact t.diagonal g s fits z
    | link g p z => exact t.link g p z
  · intro h
    constructor
    · intro e z
      exact (le_inv_mul_iff₀ (Real.exp_pos _)).mp (h _ (Allowed.edge e z))
    · exact fun g s fits z => h _ (Allowed.diagonal g s fits z)
    · exact fun g p z => h _ (Allowed.link g p z)

theorem safe_iff_seed :
    Safe (rules d K c) (oneBox (Arena d) K) ↔ ∃ S : Seed (Arena d) K, SeedTests S c := by
  constructor
  · intro ok
    exact ⟨extends_rules.seed ok,(tests_iff_rules _).mpr (extends_rules.seed_valid ok)⟩
  · rintro ⟨S,t⟩ r p
    exact S.unit.ge.trans (p.sound ((tests_iff_rules S).mp t))

theorem finite_iff_gauge (hc : 0 < c) :
    FiniteTests (rules d K c) (oneBox (Arena d) K) ↔
      ∃ F : Gauge (Arena d) K, Tests (F.cost c hc.le) :=
  (finite_iff_safe extends_rules.total extends_rules.unit).trans
    (safe_iff_seed.trans (seed_iff_gauge hc))

theorem separation_of_no_discount (h : ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧
    ∃ c : ℝ, 0 < c ∧ Safe (rules d K c) (oneBox (Arena d) K)) : VF K ⊂ VBP K := by
  apply separation_of_seed
  intro N
  obtain ⟨d,hd,c,hc,ok⟩ := h N
  exact ⟨d,hd,c,hc,safe_iff_seed.mp ok⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
