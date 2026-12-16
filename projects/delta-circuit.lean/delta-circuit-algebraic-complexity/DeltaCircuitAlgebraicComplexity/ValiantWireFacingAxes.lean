import DeltaCircuitAlgebraicComplexity.ValiantWireFacingFixed

/-! Complementing the orientation is transposition. Both row and
column tests hold on the very same space with no new dimension loss. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}

open Module

variable {p : ℕ} {W : Submodule K (Word E w → K)}

def opposite (s : E → Bool) : E → Bool := fun e => !s e

omit [Fintype E] [Field K] in
theorem read_opposite (s : E → Bool) (F : Table E K w) :
    read (opposite s) F = (read s F)ᵀ := by
  ext x y
  change F (assemble (opposite s) x y) = F (assemble s y x)
  congr 1
  apply Prod.ext <;> funext e <;> cases h : s e <;>
    simp [assemble,dup,splice,face,opposite,h]

theorem opposite_skew (s : E → Bool) (c : Ends E Bool) (p : ℕ) :
    skew (opposite s) p c ↔ skew s p c := by
  have sign (r : Bool) (e : E) :
      signAt (orient (opposite s) c) r e = signAt (orient s c) (!r) e := by
    cases r <;> cases h : s e <;> cases l : c.1 e <;> cases k : c.2 e <;>
      simp [signAt,orient,opposite,h,l,k]
  simp only [skew,sign]
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨!r,hr⟩
  · rintro ⟨r,hr⟩
    exact ⟨!r,by simpa only [Bool.not_not] using hr⟩

theorem opposite_band (a : I → Ends E Bool) (s : E → Bool) (p : ℕ) :
    band a (opposite s) p = band a s p := by
  ext i
  simp [band,opposite_skew]

theorem Silent.left_zero (quiet : Silent W o a u v p)
    (s : E → Bool) (i : I) (hit : skew s p (a i)) {x : Word E w → K} (hx : x ∈ W) :
    x ᵥ* raw s o a u v i = 0 := by
  have eq := quiet (opposite s) i ((opposite_skew _ _ _).mpr hit) x hx
  rwa [raw,read_opposite,Matrix.mulVec_transpose] at eq

theorem Silent.both (quiet : Silent W o a u v p)
    (total : ∀ z, agree K z = ∑ i, piece (a i) o (u i) (v i) z)
    (s : E → Bool) {x : Word E w → K} (hx : x ∈ W) :
    let M := read s (portion (band a s p) o a u v)
    M *ᵥ x = x ∧ x ᵥ* M = x := by
  refine ⟨quiet.fixed total s hx,?_⟩
  have eq := quiet.fixed total (opposite s) hx
  rw [opposite_band,read_opposite,Matrix.mulVec_transpose] at eq
  exact eq

theorem shared_axes (total : ∀ z, agree K z = ∑ i, piece (a i) o (u i) (v i) z)
    (room : p+2 ≤ Fintype.card E) (large : 2 ^ Fintype.card E < w)
    (small : Fintype.card I < w^p) :
    ∃ W : Submodule K (Word E w → K), (w-1)*w^(Fintype.card E-1) < finrank K W ∧
      ∀ s, ∀ x ∈ W,
        (∀ i, skew s (p+2) (a i) → raw s o a u v i *ᵥ x = 0 ∧ x ᵥ* raw s o a u v i = 0) ∧
        let M := read s (portion (band a s (p+2)) o a u v)
        M *ᵥ x = x ∧ x ᵥ* M = x := by
  obtain ⟨W,quiet,dim,_⟩ := broad_space total room large small
  exact ⟨W,dim,fun s x hx => ⟨fun i hit =>
    ⟨quiet s i hit x hx,quiet.left_zero s i hit hx⟩,quiet.both total s hx⟩⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
