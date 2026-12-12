import DeltaCircuitInteractive.PCPExpansionPadding

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

variable {m r d t : ℕ}

/-- A fiber consists of all tapes at its parent, followed by the
residual points mapped to that parent. -/
def groupSplit (extra : Fin r ↪ Fin m) (v : Fin m) :
    Group (parent (d := d) (t := t) extra) v ≃ ((Fin t → Fin d) ⊕ Group extra v) where
  toFun
    | ⟨.inl (_,w), _⟩ => .inl w
    | ⟨.inr y, h⟩ => .inr ⟨y,h⟩
  invFun
    | .inl w => ⟨.inl (v,w), rfl⟩
    | .inr y => ⟨.inr y.val, y.property⟩
  left_inv := by
    rintro ⟨⟨x,w⟩ | y,h⟩
    · change x = v at h
      subst x
      rfl
    · rfl
  right_inv := by
    rintro (w | ⟨y,h⟩) <;> rfl

def residual (extra : Fin r ↪ Fin m) (v : Fin m) := Fintype.card (Group extra v)

theorem residual_le_one (extra : Fin r ↪ Fin m) (v : Fin m) : residual extra v ≤ 1 := by
  have inj : Function.Injective (fun _ : Group extra v => ()) := by
    intro x y _
    exact Subtype.ext (extra.injective (x.property.trans y.property.symm))
  simpa only [residual, Fintype.card_unit] using Fintype.card_le_of_injective _ inj

/-- No enumeration of the full padded layer. Only the remainder
domain is used to rank any extra point. -/
def localIndex (extra : Fin r ↪ Fin m) (v : Fin m) :
    Group (parent (d := d) (t := t) extra) v ≃ Fin (d^t + residual extra v) :=
  (groupSplit extra v).trans ((Equiv.sumCongr finFunctionFinEquiv
    (groupOrder extra (Equiv.refl (Fin r)) v)).trans finSumFinEquiv)

theorem localIndex_path (extra : Fin r ↪ Fin m) (v : Fin m) (w : Fin t → Fin d) :
    (localIndex (d := d) (t := t) extra v ⟨.inl (v,w),rfl⟩).val =
      (finFunctionFinEquiv w).val := rfl

theorem localIndex_extra (extra : Fin r ↪ Fin m) (y : Fin r) (d t : ℕ) :
    (localIndex (d := d) (t := t) extra (extra y) ⟨.inr y,rfl⟩).val = d^t := by
  let j : Fin (residual extra (extra y)) :=
    groupOrder extra (Equiv.refl (Fin r)) (extra y) ⟨y,rfl⟩
  change d^t + j.val = d^t
  have bound := residual_le_one extra (extra y)
  omega

theorem local_size (extra : Fin r ↪ Fin m) (v : Fin m) (d t : ℕ) :
    Fintype.card (Group (parent (d := d) (t := t) extra) v) = d^t + residual extra v :=
  (Fintype.card_congr (localIndex extra v)).trans (Fintype.card_fin _)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
