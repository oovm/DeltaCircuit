import DeltaCircuitAlgebraicComplexity.ValiantGridRedemption

/-! Forward derivations can buy wires but cannot cancel them. They
remain valid under local reindexings of tensor product alphabets. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions Pricing

variable {d : ℕ} {K : Type} [Field K] {c r : ℝ}

def demand (K : Type) [Field K] (e : Fin d) : Format (Arena d) K :=
  signal K (0 : Grid d) (fun i : Site d => i = .inr (e,false) ∨ i = .inr (e,true))

inductive Supply (d : ℕ) (K : Type) [Field K] (c : ℝ) : Format (Arena d) K → ℝ → Prop where
  | target (e : Fin d) : Supply d K c (demand K e) (Real.exp (2/c))
  | diagonal (g : Grid d) (s : Profile ℕ) (fits : ∀ i ∈ s.slots, i ≤ d) :
    Supply d K c (signal K g (members d s)) (Real.exp (stepSize d * width d (read g) s / c))
  | link (g : Grid d) (p : Port d) :
    Supply d K c (signal K g (fun i : Site d => i = .inl (endpoint p) ∨ i = .inr p))
      (Real.exp (lengthAt d (read g) (stepSize d) p / c))

def Locally (x y : Format (Arena d) K) : Prop :=
  letI := x.finite
  Restricts x.data y.data

inductive Forward (d : ℕ) (K : Type) [Field K] (c : ℝ) : Format (Arena d) K → ℝ → Prop where
  | leaf {x r h} (b : Basic (Arena d) K (.bound x r h)) : Forward d K c x r
  | map {x y : Format (Arena d) K} {r} (p : Forward d K c x r)
      (h : Locally x y) :
      Forward d K c y r
  | buy {x y r k} (p : Forward d K c x r) (h : Supply d K c y k) :
      Forward d K c (x.pair y) (k*r)
  | sum {A : Type} [Fintype A] {x y : Tensor (Arena d) A K} {r s}
      (p : Forward d K c (box x) r) (q : Forward d K c (box y) s) :
      Forward d K c (box (x+y)) (r+s)

namespace Forward
variable {x y z : Format (Arena d) K}

theorem rename (p : Forward d K c x r) (e : y.alphabet ≃ x.alphabet)
    (h : ∀ v, y.data v = x.data (fun i => e (v i))) : Forward d K c y r := by
  let := x.finite
  let := y.finite
  apply p.map
  change Restricts x.data y.data
  have u := Blocks.select e.toEmbedding x.data
  rw [← show (fun v : Arena d → y.alphabet => x.data (fun i => e (v i))) = y.data
    from (funext h).symm]
  exact u

theorem comm (p : Forward d K c (x.pair y) r) : Forward d K c (y.pair x) r :=
  p.rename (Equiv.prodComm y.alphabet x.alphabet) (fun _ => mul_comm _ _)

theorem assoc (p : Forward d K c ((x.pair y).pair z) r) :
    Forward d K c (x.pair (y.pair z)) r :=
  p.rename (Equiv.prodAssoc x.alphabet y.alphabet z.alphabet).symm
    (fun _ => (mul_assoc _ _ _).symm)

theorem unassoc (p : Forward d K c (x.pair (y.pair z)) r) :
    Forward d K c ((x.pair y).pair z) r :=
  p.rename (Equiv.prodAssoc x.alphabet y.alphabet z.alphabet)
    (fun _ => mul_assoc _ _ _)

theorem right_unit (p : Forward d K c x r) :
    Forward d K c (x.pair (oneBox _ _)) r :=
  p.rename (Equiv.prodPUnit x.alphabet) (fun _ => mul_one _)

theorem swap_last (p : Forward d K c ((x.pair y).pair z) r) :
    Forward d K c ((x.pair z).pair y) r :=
  p.rename (Equiv.prodAssoc x.alphabet z.alphabet y.alphabet |>.trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      (Equiv.prodAssoc x.alphabet y.alphabet z.alphabet).symm))
    (fun _ => mul_right_comm _ _ _)

end Forward
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
