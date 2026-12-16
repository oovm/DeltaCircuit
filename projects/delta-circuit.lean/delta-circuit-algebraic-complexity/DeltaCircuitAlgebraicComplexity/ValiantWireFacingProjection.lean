import DeltaCircuitAlgebraicComplexity.ValiantWireFacingPool
import DeltaCircuitAlgebraicComplexity.ValiantWireOrientation

/-! A low residual must still complete the full equality table. Probe
only the terms left outside, billing the residual its actual rank just
once, even on a proper subset of the crossing coordinates. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}

variable {s : E → Bool} {G : Table E K w}

theorem complete (s : E → Bool) (hg : G ∈ outside S o a u v side) :
    ∃ (T : Type) (_ : Fintype T), Fintype.card T = cutRank (face s) (agree K - G) ∧
      Realizes K (Sum.elim (fun i : ↥(univ \ S : Finset I) => a i)
        (fun _ : T => face s)) o := by
  obtain ⟨f,rfl⟩ := hg
  let R := (univ : Finset I) \ S
  let H := partners o a u v R side f
  obtain ⟨T,ft,U,V,size,fac⟩ := factor_cut (face s) (agree K - H) o
  let left (i : ↥R) := if side i then f i else u i
  let right (i : ↥R) := if side i then v i else f i
  refine ⟨T,ft,size,Sum.elim left U,Sum.elim right V,?_⟩
  intro z
  have first : (∑ i : ↥R, left i (splice (a i) z o) * right i (splice (a i) o z)) = H z := by
    change _ = (∑ j ∈ R, replace (a j) o (u j) (v j) (side j) (f j)) z
    rw [Finset.sum_apply,← sum_finset_coe (fun j => replace (a j) o (u j) (v j) (side j) (f j) z) R]
    apply sum_congr rfl
    intro i _
    cases e : side i <;> simp [left,right,replace,piece,e]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  rw [first,← fac,Pi.sub_apply,add_sub_cancel]

omit [Fintype E] in
theorem face_leaks (J : Finset E) (s : E → Bool) :
    leaks J (orient s (face s)) false = 0 := by
  have eq : orient s (face s) = (fun _ => false,fun _ => true) := by
    apply Prod.ext <;> funext e <;> cases h : s e <;> simp [orient,face,h]
  simp [eq,leaks,wrong]

theorem residual_projection (hg : G ∈ outside S o a u v side)
    (J : Finset E) (s : E → Bool) (rev : I → Bool) :
    w ^ J.card ≤ (∑ i ∈ univ \ S, w ^ leaks J (orient s (a i)) (rev i)) +
      cutRank (face s) (agree K - G) := by
  obtain ⟨T,ft,len,real⟩ := complete s hg
  have proj := (real.orient s).projection J
    (Sum.elim (fun i => rev i.val) (fun _ => false))
  rw [Fintype.sum_sum_type] at proj
  simp only [Function.comp_apply,Sum.elim_inl,Sum.elim_inr,face_leaks,pow_zero,
    sum_const,card_univ,smul_eq_mul,mul_one,len] at proj
  rw [← sum_finset_coe (fun i => w ^ leaks J (orient s (a i)) (rev i)) (univ \ S)]
  exact proj

theorem residual_saving (hg : G ∈ outside S o a u v side)
    (J : Finset E) (s : E → Bool) (rev : I → Bool) {p : ℕ}
    (pos : 0 < w) (room : p ≤ J.card)
    (save : ∀ i ∉ S, (p : ℤ) ≤ ∑ e ∈ J, signAt (orient s (a i)) (rev i) e) :
    w ^ p ≤ (univ \ S : Finset I).card + cutRank (face s) (agree K - G) := by
  obtain ⟨T,ft,len,real⟩ := complete s hg
  rw [← len,← Fintype.card_coe,← Fintype.card_sum]
  apply real.saving J s (Sum.elim (fun i => rev i.val) (fun _ => false)) pos
  rintro (i|t)
  · exact save i (mem_sdiff.mp i.property).2
  · have eq := sign_sum J (orient s (face s)) false
    rw [face_leaks] at eq
    simp only [Sum.elim_inr]
    omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
