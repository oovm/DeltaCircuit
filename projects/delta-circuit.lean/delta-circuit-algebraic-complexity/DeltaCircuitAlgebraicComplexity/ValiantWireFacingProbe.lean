import DeltaCircuitAlgebraicComplexity.ValiantWireFacingPacked

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}


/-- Tests may distinguish the two ends on J. Everywhere else they see
only the unordered pair, with arbitrary dependence between wires. -/
def OpenOn (J : Finset E) (H : Table E K w) : Prop :=
  ∀ s : E → Bool, (∀ e ∈ J, s e = false) → ∀ z, H (orient s z) = H z

def pairing (H F : Table E K w) : K := ∑ z, H z * F z

def Passes (r : ℕ) (F : Table E K w) : Prop :=
  ∀ J : Finset E, J.card ≤ r → ∀ H, OpenOn J H → pairing H F = pairing H (agree K)

variable {J : Finset E} {H F : Table E K w} {r : ℕ}

theorem OpenOn.shift (h : OpenOn J H) (s : E → Bool) (hs : ∀ e ∈ J, s e = false)
    (F : Table E K w) : pairing H (F ∘ orient s) = pairing H F := by
  let flip : Input E w ≃ Input E w := ⟨orient s,orient s,orient_twice s,orient_twice s⟩
  unfold pairing
  exact Fintype.sum_equiv flip _ _ fun z => by simp [flip,h s hs]

def mismatch (z : Input E w) : Finset E := univ.filter fun e => z.1 e ≠ z.2 e


theorem OpenOn.point {z : Input E w} (outside : ∀ e ∉ J, z.1 e = z.2 e) :
    OpenOn J (fun x => if x = z then (1 : K) else 0) := by
  intro s hs x
  have fixed : orient s z = z := by
    apply Prod.ext <;> funext e <;> by_cases he : e ∈ J
    · simp [orient,hs e he]
    · simp [orient,outside e he]
    · simp [orient,hs e he]
    · simp [orient,outside e he]
  have iff : orient s x = z ↔ x = z := by
    constructor
    · intro eq
      rw [← orient_twice s x,eq,fixed]
    · rintro rfl
      exact fixed
  simp only [iff]

theorem Passes.near (h : Passes r F) (z : Input E w) (few : (mismatch z).card ≤ r) :
    F z = agree K z := by
  have off : ∀ e ∉ mismatch z, z.1 e = z.2 e := by simp [mismatch]
  simpa [pairing,ite_mul] using h _ few _ (OpenOn.point off)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
