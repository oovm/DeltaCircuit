import DeltaCircuitAlgebraicComplexity.ValiantGridArena

/-! It suffices to price one finite network per selected chain length.
The only geometric tests are shared bits; the ordinary sum bound is
used solely on tensors supported at the common terminals. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions

variable {d B : ℕ} {A K : Type} [Field K]

theorem fixed_ne (a : A) {f : Table d A K} (h : f ≠ 0) : fixed a f ≠ 0 := by
  intro zero
  apply h
  funext x
  simpa [fixed] using congrFun zero (Sum.elim (fun _ => a) x)

theorem fixed_add (a : A) (f g : Table d A K) : fixed a (f+g) = fixed a f + fixed a g := by
  funext y
  simp only [fixed, Pi.add_apply]
  split <;> simp

def bit (P : Cost (Arena d) K) (g : Grid d) (S : Site d → Prop) : ℝ :=
  P.val (array K (share false (Idle.image (place g) S)))

structure Tests (P : Cost (Arena d) K) : Prop where
  edge : ∀ e : Fin d, 2 ≤ bit P 0 (fun i => i = .inr (e,false) ∨ i = .inr (e,true))
  diagonal : ∀ (g : Grid d) (s : Profile ℕ), (∀ i ∈ s.slots, i ≤ d) →
    bit P g (members d s) ≤ stepSize d * width d (read g) s
  link : ∀ (g : Grid d) (p : Port d),
    bit P g (fun i => i = .inl (endpoint p) ∨ i = .inr p) ≤ lengthAt d (read g) (stepSize d) p

def Addition (P : Cost (Arena d) K) (B : ℕ) : Prop :=
  ∀ w : ℕ, BinaryBound (fun f : Table d (Fin (2^w)) K => P.val (fixed 0 f)) B

theorem addition_of_global (P : Cost (Arena d) K)
    (h : ∀ w : ℕ, BinaryBound (fun x : Tensor (Arena d) (Fin (2^w)) K => P.val x) B) :
    Addition P B := by
  intro w f g hf hg hfg
  have nz := fixed_ne 0 hfg
  rw [fixed_add] at nz
  dsimp only
  rw [fixed_add]
  exact h w _ _ (fixed_ne 0 hf) (fixed_ne 0 hg) nz

def Tests.system {P : Cost (Arena d) K} (t : Tests P) (add : Addition P B) : System K d B where
  cost := atGrid P
  common g w f := (common P g 0 f).trans (common P 0 0 f).symm
  add w := by
    intro f g hf hg hfg
    simp only [common]
    exact add w f g hf hg hfg
  edge e := (t.edge e).trans_eq (shared P 0 false _).symm
  share_le g s fits := (shared P g false _).le.trans (t.diagonal g s fits)
  link g p := (shared P g false _).le.trans (t.link g p)

theorem separation_of_arena (h : ∀ N : ℕ, ∃ d B : ℕ, N ≤ d ∧
    ∃ P : Cost (Arena d) K, Tests P ∧ Addition P B) : VF K ⊂ VBP K := by
  apply separation
  intro N
  obtain ⟨d,B,hd,P,t,a⟩ := h N
  exact ⟨d,B,hd,⟨t.system a⟩⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
