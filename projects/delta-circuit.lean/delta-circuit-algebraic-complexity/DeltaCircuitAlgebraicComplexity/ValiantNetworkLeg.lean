import DeltaCircuitAlgebraicComplexity.ValiantNetworkAddress

/-! One independent wire per exposed port. At a matrix slot only the
incident coordinates survive, and the two boundary states stay fixed. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Mixed Terminal

variable {d : ℕ} {Q K : Type}

def endpoint : Port d → Fin (d+1)
  | (e, false) => e.castSucc
  | (e, true) => e.succ

def wire (base : Q) (i j : Site d) :=
  share base (fun k => k = i ∨ k = j)

def legs (d : ℕ) (base : Q) : Words (Site d) (Assignment d Q) :=
  pack (fun p => wire base (.inl (endpoint p)) (.inr p))

theorem legs_port (base : Q) (x : Assignment d Q) (p : Port d) :
    legs d base x (.inr p) p = x p := by
  simp [legs, pack, wire, share]

theorem legs_slot (base a b : Q) (x : Assignment d Q) (i : Fin (d+1)) :
    Terminal.read a b (legs d base x (.inl i)) i.val = Terminal.read a b x i.val := by
  unfold Terminal.read
  apply Prod.ext
  · simp only
    split
    · next hi =>
        have h : i = (⟨i.val,hi⟩ : Fin d).castSucc := Fin.ext rfl
        exact ite_eq_left (Or.inl (congrArg Sum.inl h))
    · rfl
  · simp only
    split
    · next hi =>
        have h : i = (⟨i.val-1,by omega⟩ : Fin d).succ := by
          apply Fin.ext
          simp only [Fin.val_succ]
          omega
        exact ite_eq_left (Or.inl (congrArg Sum.inl h))
    · rfl

def input [Fintype Q] (K : Type) [Field K] (d : ℕ) (base : Q) (s : Profile ℕ) :=
  tensor (array K (addresses d s))
    (bundle (fun p : Port d => array K (wire base (.inl (endpoint p)) (.inr p))))

theorem input_eq [Fintype Q] (K : Type) [Field K] (d : ℕ) (base : Q) (s : Profile ℕ) :
    input K d base s = array K (pair (addresses d s) (legs d base)) := by
  rw [array_pair, legs, array_pack]
  rfl

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
