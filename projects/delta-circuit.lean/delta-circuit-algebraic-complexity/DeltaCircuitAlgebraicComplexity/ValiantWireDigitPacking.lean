import DeltaCircuitAlgebraicComplexity.ValiantWireOrientation

/-! Independently refine each physical wire into as many small letters
as fit. The same injection at both ends preserves every zero of equality
and does not duplicate a single product. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {w q : ℕ}
  {a : I → Ends E Bool} {o : Ends E (Fin w)}

namespace Digits

abbrev Slots (n : E → ℕ) := Σ e, Fin (n e)

def expand (n : E → ℕ) (c : Ends E Bool) : Ends (Slots n) Bool :=
  (fun p => c.1 p.1,fun p => c.2 p.1)

def pack (n : E → ℕ) (enc : ∀ e, (Fin (n e) → Fin q) ↪ Fin w)
    (z : Ends (Slots n) (Fin q)) : Ends E (Fin w) :=
  (fun e => enc e (fun k => z.1 ⟨e,k⟩),fun e => enc e (fun k => z.2 ⟨e,k⟩))

omit [Fintype E] in
theorem exact (n : E → ℕ) (enc : ∀ e, (Fin (n e) → Fin q) ↪ Fin w)
    (z : Ends (Slots n) (Fin q)) : agree K (pack n enc z) = agree K z := by
  have iff : (pack n enc z).1 = (pack n enc z).2 ↔ z.1 = z.2 := by
    constructor
    · intro eq
      funext ⟨e,k⟩
      exact congrFun ((enc e).injective (congrFun eq e)) k
    · intro eq
      simp [pack,eq]
  simp only [agree,iff]

omit [Fintype E] in
theorem local_pack (n : E → ℕ) (enc : ∀ e, (Fin (n e) → Fin q) ↪ Fin w)
    (c : Ends E Bool) (z t : Ends (Slots n) (Fin q)) :
    pack n enc (splice (expand n c) z t) = splice c (pack n enc z) (pack n enc t) := by
  apply Prod.ext <;> funext e
  · cases h : c.1 e <;> simp [pack,splice,expand,h]
  · cases h : c.2 e <;> simp [pack,splice,expand,h]

end Digits
open Digits

omit [Fintype E] in
theorem Realizes.digits (h : Realizes K a o) (n : E → ℕ) (room : ∀ e, q ^ n e ≤ w)
    (t : Ends (Slots n) (Fin q)) : Realizes K (expand n ∘ a) t := by
  have fit (e : E) : Nonempty ((Fin (n e) → Fin q) ↪ Fin w) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using room e)
  let enc := fun e => Classical.choice (fit e)
  obtain ⟨u,v,eq⟩ := h
  refine ⟨fun i z => u i (splice (a i) (pack n enc z) o),
    fun i z => v i (splice (a i) o (pack n enc z)),fun z => ?_⟩
  rw [← Digits.exact n enc z,eq]
  simp only [Function.comp_apply,local_pack,splice_left,splice_right]

/-- The measured exponent is a weighted signed sum. A physical wire
can contribute zero positions and its endpoints can be reversed. -/
theorem Realizes.digit_saving (h : Realizes K a o) (n : E → ℕ)
    (room : ∀ e, q ^ n e ≤ w) (pos : 0 < q) (s : E → Bool) (rev : I → Bool)
    {p : ℕ} (save : ∀ i, (p : ℤ) ≤ ∑ e, (n e : ℤ) * signAt (Branch.orient s (a i)) (rev i) e) :
    q ^ p ≤ Fintype.card I := by
  let t : Ends (Slots n) (Fin q) := (fun _ => ⟨0,pos⟩,fun _ => ⟨0,pos⟩)
  apply (h.digits n room t).saving univ (fun j => s j.1) rev pos
  intro i
  rw [Fintype.sum_sigma]
  refine (save i).trans_eq ?_
  apply sum_congr rfl
  intro e _
  change (n e : ℤ) * signAt (Branch.orient s (a i)) (rev i) e =
    ∑ _j : Fin (n e), signAt (Branch.orient s (a i)) (rev i) e
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
