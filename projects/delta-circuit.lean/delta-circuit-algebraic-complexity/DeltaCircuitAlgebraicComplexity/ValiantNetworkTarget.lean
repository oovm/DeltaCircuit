import DeltaCircuitAlgebraicComplexity.ValiantNetworkSeries

/-! The common target is locally equivalent to a product of d
independent equality wires, even with the extra matrix sites present. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Terminal

variable {d : ℕ} {Q K : Type}

def along (d : ℕ) (a : Q) (e : Fin d) : Words (Site d) Q :=
  wire a (.inr (e,false)) (.inr (e,true))

def scatter (a : Q) : Site d → Q → Fin d → Q
  | .inl _, _, _ => a
  | .inr p, v, e => if p.1 = e then v else a

def gather (a : Q) : Site d → (Fin d → Q) → Q
  | .inl _, _ => a
  | .inr p, v => v p.1

theorem scatter_copy (a : Q) (r : Fin d → Q) (i : Site d) :
    scatter a i (copyEdge d a r i) = pack (along d a) r i := by
  funext e
  rcases i with i | ⟨j,b⟩
  · simp [scatter, pack, along, wire, share]
  · cases b <;> by_cases h : j = e <;>
      simp [scatter, copyEdge, pack, along, wire, share, h]

theorem gather_copy (a : Q) (r : Fin d → Q) (i : Site d) :
    gather a i (pack (along d a) r i) = copyEdge d a r i := by
  rw [← scatter_copy]
  cases i <;> simp [scatter, gather, copyEdge]

theorem target_wires [Fintype Q] (K : Type) [Field K] (d : ℕ) (a : Q) :
    Restricts (pad a (equality d Q K)) (bundle (fun e => array K (along d a e))) ∧
    Restricts (bundle (fun e => array K (along d a e))) (pad a (equality d Q K)) := by
  rw [target_series, ← array_pack (K := K) (along d a)]
  exact ⟨relabel K (copyEdge d a) (pack (along d a)) (scatter a) (scatter_copy a),
    relabel K (pack (along d a)) (copyEdge d a) (gather a) (gather_copy a)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
