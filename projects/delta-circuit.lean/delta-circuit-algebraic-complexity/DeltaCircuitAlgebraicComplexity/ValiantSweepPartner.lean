import DeltaCircuitAlgebraicComplexity.ValiantSweepOverlap

/-! A partner of high overlap cost is not just a different summand.
Every block-compatible reading of that partner changes many ports. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {d m h t : ℕ} {a b : Q}
  {c e : Side} {g : Atom d t → Ports Q d → K} {i j : Atom d t}

theorem move_one (a : Q) (c : Side) {f : Ports Q d → K}
    (low : Separated (fun x y => f (join e x y)) 1) :
    Separated (fun x y => f (join c x y)) (Fintype.card Q ^ transfer d c e) := by
  obtain ⟨u,v,eq⟩ := one_product low
  change ∀ x y, f (join e x y) = u x * v y at eq
  let H := fun (s : Msg Q d c e) (t : Msg Q d e c) (x y : Ports Q d) =>
    f (rebuild a c e s t x y)
  have one (s : Msg Q d c e) (t : Msg Q d e c) : Separated (H s t) 1 := by
    have same : H s t = fun x y => u (join c x (fill a t)) * v (join c (fill a s) y) :=
      funext fun x => funext fun y => eq _ _
    rw [same]
    exact Separated.single _ _
  have bound := EdgeProbe.coded (g := H) (tell c e) (tell e c) one
  simpa only [H,faithful,Msg,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
    transfer,fee,pow_add] using bound

theorem partner_far (a : Q) (pure : Pure g) (ok : Fits i c)
    (high : Expensive (g i * g j) c (Fintype.card Q ^ h)) :
    i ≠ j ∧ Expensive (g j) c (Fintype.card Q ^ h) ∧
      ∀ e, Fits j e → h < transfer d c e := by
  let _ : Nonempty Q := ⟨a⟩
  have pos : 0 < Fintype.card Q := Fintype.card_pos
  have big : Expensive (g j) c (Fintype.card Q ^ h) := by
    intro r cost
    have le := high (1*r) ((pure i c ok).mul cost)
    simpa only [one_mul] using le
  refine ⟨?_,big,fun e he => ?_⟩
  · intro same
    subst j
    exact (Nat.one_le_pow h _ pos).not_gt (big 1 (pure i c ok))
  · have sharp := big _ (move_one a c (pure j e he))
    exact lt_of_not_ge fun le => sharp.not_ge (Nat.pow_le_pow_right pos le)

def PartnerTable (K : Type) [Field K] (d m h t : ℕ) (a b : Q) : Prop :=
  ∃ (g : Atom d t → Ports Q d → K) (i : Atom d t), Pure g ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z) ∧
    (∃ c, Fits i c ∧ c 0 = true ∧ m ≤ (boundary c d).card) ∧
    ∀ c, Fits i c → c 0 = true → m ≤ (boundary c d).card →
      ∃ j, i ≠ j ∧ Expensive (g i * g j) c (Fintype.card Q ^ h) ∧
        Expensive (g j) c (Fintype.card Q ^ h) ∧ ∀ e, Fits j e → h < transfer d c e

theorem formula_partner [DecidableEq Q]
    (small : Formula (entry K (List.range (d+1)) a b) (2^t))
    (long : 2^m < 2*(d+1)) (hd : m ≤ d)
    (few : allowance d t ^ 2 * Fintype.card Q ^ h < Fintype.card Q ^ m) :
    PartnerTable K d m h t a b := by
  obtain ⟨g,pure,eq⟩ := atom_expansion (products_of_formula List.nodup_range (by simp) small)
  have bound := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (atom_count d t) 2)).trans_lt few
  obtain ⟨i,hi⟩ := expensive_overlap eq hd bound
  obtain ⟨c,hc,root⟩ := oriented t long
  refine ⟨g,i,pure,eq,⟨c i.1,(hc i.1).1,root _,?_⟩,?_⟩
  · rw [← across_card]
    exact (hc i.1).2
  · intro e ok start large
    obtain ⟨j,high⟩ := hi e start large
    obtain ⟨ne,big,far⟩ := partner_far a pure ok high
    exact ⟨j,ne,high,big,far⟩

theorem collapse_partner (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ h d W : ℕ, let m := (8*k+1)*2+h
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ allowance d t < w^(8*k+1) ∧
          ∀ a b : Fin w, PartnerTable K d m h t a b := by
  obtain ⟨_,A,k,form⟩ := Chain.collapse small (Path.family_in_vbp K)
  refine ⟨k,fun h d W hd long => ?_⟩
  obtain ⟨w,t,wide,fit,few⟩ := Live.scale A k d (8*k+1) W
  rw [Nat.choose_self,mul_one] at few
  refine ⟨w,t,wide,few,fun a b => ?_⟩
  obtain ⟨_,tr,cost⟩ := Path.project_formula (branch K (List.range (d+1)) a b) (form _)
  have bound : Formula (entry K (List.range (d+1)) a b) (2^t) := ⟨_,tr,cost.trans fit⟩
  apply formula_partner bound long hd
  rw [Fintype.card_fin,pow_add w ((8*k+1)*2),pow_mul]
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left few (by decide)) (pow_pos (by omega) _)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
