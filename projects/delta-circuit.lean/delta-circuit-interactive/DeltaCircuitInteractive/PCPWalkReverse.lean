import DeltaCircuitInteractive.PCPWalkPorts

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

abbrev PortSet (d : ℕ) := Fin ((d+d)+(d+d))

def flip (d : ℕ) : Equiv.Perm (PortSet d) :=
  let swap := finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin d) (Fin d)).trans finSumFinEquiv)
  finSumFinEquiv.symm.trans ((Equiv.sumCongr swap (Equiv.refl _)).trans finSumFinEquiv)

def Reversible (H : Regular P e q) (j : Equiv.Perm (Fin e)) : Prop :=
  Function.Involutive j ∧ ∀ i, H.step (j i) = (H.step i).symm ∧
    ∀ x a b, H.test (H.step i x) (j i) b a = H.test x i a b

theorem flip_twice (d : ℕ) : Function.Involutive (flip d) := by
  intro i
  obtain ⟨i,rfl⟩ := (@finSumFinEquiv (d+d) (d+d)).surjective i
  cases i <;> simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, flip]

theorem reversible (G : Regular P d q) : Reversible (lazyWalk G) (flip d) := by
  refine ⟨flip_twice d, ?_⟩
  intro i
  obtain ⟨i,rfl⟩ := (@finSumFinEquiv (d+d) (d+d)).surjective i
  cases i with
  | inr j => simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, flip, lazyWalk, join, idle]
  | inl j =>
    obtain ⟨k,rfl⟩ := (@finSumFinEquiv d d).surjective j
    cases k <;> simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, flip, lazyWalk, join, reverse]

theorem stationary (G : Regular P d q) (i : Fin (d+d)) :
    (lazyWalk G).step (finSumFinEquiv (.inr i)) = Equiv.refl P ∧
      ∀ x a b, (lazyWalk G).test x (finSumFinEquiv (.inr i)) a b = true := by
  simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, lazyWalk, join, idle]

theorem backward (H : Regular P e q) {j : Equiv.Perm (Fin e)} (rev : Reversible H j)
    (x : P) (i : Fin e) (f : P → Fin q) :
    H.step (j i) (H.step i x) = x ∧
      (H.graph (H.step i x,j i)).passes f = (H.graph (x,i)).passes f := by
  have back : H.step (j i) (H.step i x) = x := by rw [(rev.2 i).1, Equiv.symm_apply_apply]
  refine ⟨back, ?_⟩
  simp only [Regular.graph, Edge.passes, back, (rev.2 i).2]

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
