import DeltaCircuitAlgebraicComplexity.ValiantGridIntermediate

/-! Even the finite grid and the ordinary addition bound exclude
nonnegative combinations of flattening prices. A constituent may
place every terminal on one side and cut only idle slots. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Terminal Blocks

namespace Grid

variable {d : ℕ} {K J : Type} [Field K] [Fintype J] [Nonempty (Port d)]
    {P : Cost (Arena d) K}

theorem Tests.broadcast_le (t : Tests P) (i : Fin d) :
    2 ≤ rate (terminal P) (fun _ => True) := by
  refine (t.opposite i).trans ((terminal P).mono ?_)
  let S := ends (i,false) (i,true)
  refine relabel K (share false (fun _ : Port d => True)) (share false S)
    (fun p b => share false S b p) ?_
  intro b p
  simp [share]

theorem Tests.no_binary_sum (t : Tests P) (hd : 3 ≤ d) {B : ℕ} (add : Addition P B)
    (Q : J → Cost (Port d) K)
    (binary : ∀ j p q, rate (Q j) (ends p q) = 0 ∨
      rate (Q j) (ends p q) = rate (Q j) (fun _ => True)) :
    ¬ Decomposes (terminal P) Q := by
  intro rep
  have bound (w : ℕ) : BinaryBound
      (fun x : Tensor (Port d) (Fin (2^w)) K => (terminal P).val x) (B:ℝ) := by
    intro x y hx hy hxy
    dsimp only
    simp only [terminal_val P (0 : Fin (2^w))]
    exact add w x y hx hy hxy
  obtain ⟨p,q,_,lo,hi⟩ := t.intermediate hd
  have choice := rep.rigid (S := ends p q) (T := fun _ => True)
    ⟨p,Or.inl rfl⟩ ⟨p,trivial⟩ (fun j => binary j p q) bound
  rcases choice with z | full
  · linarith only [lo,z]
  · exact hi.not_ge ((t.broadcast_le p.1).trans_eq full.symm)

theorem cut_binary {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (e : L ⊕ R ≃ Arena d) (K : Type) [Field K] (c : ℝ) (hc : 0 ≤ c) (S : Port d → Prop) :
    rate (terminal (Cut.cost e K c hc)) S = 0 ∨
    rate (terminal (Cut.cost e K c hc)) S =
      rate (terminal (Cut.cost e K c hc)) (fun _ => True) := by
  let a := Equiv.sumComm (Port d) (Slot d)
  have eq (U : Port d → Prop) : rate (terminal (Cut.cost e K c hc)) U =
      (Cut.cost e K c hc).val (array K (share false (Idle.image a U))) := by
    rw [rate, terminal, Idle.pin_price _ _ false, Idle.pin_share]
  rw [eq, eq]
  by_cases h : Cut.crosses e (Idle.image a S)
  · right
    have mono (x : Arena d) : Idle.image a S x → Idle.image a (fun _ => True) x := by
      unfold Idle.image
      cases a.symm x <;> simp
    obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := h
    have h1 : Cut.crosses e (Idle.image a S) := ⟨⟨l,hl⟩,⟨r,hr⟩⟩
    have h2 : Cut.crosses e (Idle.image a (fun _ => True)) :=
      ⟨⟨l,mono _ hl⟩,⟨r,mono _ hr⟩⟩
    simp only [Cut.cost, Cut.share_across e K false h1, Cut.share_across e K false h2]
  · exact Or.inl (Cut.local_free e K c hc false h)

omit [Nonempty (Port d)] in
theorem Tests.no_rank_sum (t : Tests P) (hd : 3 ≤ d) {B : ℕ} (add : Addition P B)
    {L R : J → Type} [∀ j, Fintype (L j)] [∀ j, Fintype (R j)]
    [∀ j, DecidableEq (L j)] [∀ j, DecidableEq (R j)]
    (e : ∀ j, L j ⊕ R j ≃ Arena d) (c : J → ℝ) (hc : ∀ j, 0 ≤ c j) :
    ¬ ∀ (w : ℕ) (x : Table d (Fin (2^w)) K),
      P.val (fixed 0 x) = ∑ j, c j * Real.log (Cut.value (e j) (fixed 0 x)) := by
  have : Nonempty (Port d) := ⟨(⟨0, by omega⟩,false)⟩
  intro h
  apply t.no_binary_sum hd add (fun j => terminal (Cut.cost (e j) K (c j) (hc j)))
    (fun j p q => cut_binary (e j) K _ (hc j) (ends p q))
  intro w x
  rw [terminal_val P 0 x, h]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (terminal_val (Cut.cost (e j) K (c j) (hc j)) 0 x).symm

end Grid
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
