import DeltaCircuitAlgebraicComplexity.ValiantSweepTriangle

/-! One expansion precedes every assignment of cuts to individual
products, even to products from the same profile. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {a b : Q} {d m t h : ℕ}

def WideAt (d m t : ℕ) (c : Atom d t → Side) : Prop :=
  ∀ i, Fits i (c i) ∧ c i 0 = true ∧ m ≤ (boundary (c i) d).card

def TriangleTable (K : Type) [Field K] (d m h t : ℕ) (a b : Q) : Prop :=
  (∃ c, WideAt d m t c) ∧
  ∃ g : Atom d t → Ports Q d → K, Pure g ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z) ∧
    ∀ c, WideAt d m t c → Triangle g c m (Fintype.card Q ^ h)

theorem formula_triangle [DecidableEq Q]
    (small : Formula (entry K (List.range (d+1)) a b) (2^t))
    (long : 2^m < 2*(d+1)) (hd : m ≤ d)
    (few : allowance d t ^ 2 * (Fintype.card Q ^ h + (readCost (Fintype.card Q ^ h) + 1)) <
      Fintype.card Q ^ m) :
    TriangleTable K d m h t a b := by
  obtain ⟨g,pure,eq⟩ := atom_expansion (products_of_formula List.nodup_range (by simp) small)
  have bound := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (atom_count d t) 2)).trans_lt few
  obtain ⟨u,hu,root⟩ := oriented t long
  let _ : Nonempty Q := ⟨a⟩
  refine ⟨⟨fun i => u i.1,fun i => ⟨(hu i.1).1,root _,?_⟩⟩,g,pure,eq,fun c hc => ?_⟩
  · rw [← across_card]
    exact (hu i.1).2
  · exact triangle pure eq (fun i => (hc i).1) (fun i => (hc i).2.1)
      (fun i => (hc i).2.2) hd (Nat.one_le_pow _ _ Fintype.card_pos) bound

theorem collapse_triangle (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ h d W : ℕ, let p := 8*k+1; let m := p*2+(h*4+1)
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ allowance d t < w^p ∧
          ∀ a b : Fin w, TriangleTable K d m h t a b := by
  obtain ⟨_,A,k,form⟩ := Chain.collapse small (Path.family_in_vbp K)
  refine ⟨k,fun h d W hd long => ?_⟩
  obtain ⟨w,t,wide,fit,few⟩ := Live.scale A k d (8*k+1) (W+3)
  rw [Nat.choose_self,mul_one] at few
  refine ⟨w,t,by omega,few,fun a b => ?_⟩
  obtain ⟨_,tr,cost⟩ := Path.project_formula (branch K (List.range (d+1)) a b) (form _)
  have bound : Formula (entry K (List.range (d+1)) a b) (2^t) := ⟨_,tr,cost.trans fit⟩
  apply formula_triangle bound long hd
  rw [Fintype.card_fin,pow_add w ((8*k+1)*2),pow_mul w (8*k+1) 2]
  exact (Nat.mul_le_mul_left _ (read_power (w := w) (by omega) h)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left few (by decide)) (pow_pos (by omega) _))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
