import DeltaCircuitAlgebraicComplexity.ValiantSweepMergeTree

/-! All groups survive on wrong inputs. In particular a subgroup
supported only on legal inputs cannot take up a place in the partition. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live ChoiceTree
open scoped Classical

variable {J Q K : Type} [Fintype J] [Field K] [Fintype Q] {d p h t L n : ℕ} {a b : Q}

theorem route_survives {f : J → Ports Q d → K} {l : J → J}
    (routed : Routed f (mergeWidth p L) n l) (ex : Exclusive f (mergeWidth p L) n l)
    (test : ∀ c, Route d (mergeWidth p L) c → RouteTest f l p L c)
    (i : ↥(occupied l)) : ∃ z, Off z ∧ original f l i z ≠ 0 := by
  by_contra! zero
  obtain ⟨c,route,_⟩ := route_used routed i
  obtain ⟨j,hard,_⟩ := test c route
  obtain ⟨e,large,cheap⟩ := route_used routed j
  have low : CheapAt f l n i e := by
    have free : Readable e ((routeFiber l i.val).card*n) (fun _ => (0 : K) : Ports Q d → K) :=
      ⟨0,Nat.zero_le _,Separated.zero⟩
    exact off_read free (fun z bad => (zero z bad).symm)
  have same : i = j := Subtype.ext (ex e large i.val i.property j.val j.property low cheap)
  subst j
  exact (Nat.zero_le _).not_gt (hard (fun _ => 0) (fun z bad => (zero z bad).symm) 0 Separated.zero)

def RoutedTable (K : Type) [Field K] (d p h L t : ℕ) (a b : Q) : Prop :=
  let w := Fintype.card Q
  let m := mergeWidth (p+h) L
  ∃ (f : Atom d t → Ports Q d → K) (l : Atom d t → Atom d t), Pure f ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, f i z) ∧
    Routed f m (w^h) l ∧ Exclusive f m (w^h) l ∧
    (∀ i, ∃ z, Off z ∧ original f l i z ≠ 0) ∧
    ∀ c, Route d m c → RouteTest f l (p+h) L c

theorem formula_routed_table [DecidableEq Q]
    (small : Formula (entry K (List.range (d+1)) a b) (2^t))
    (wide : 13 ≤ Fintype.card Q) (few : allowance d t ≤ Fintype.card Q ^ p)
    (pos : 1 ≤ L) (long : 2^mergeWidth (p+h) L < 2*(d+1)) (hd : mergeWidth (p+h) L ≤ d) :
    RoutedTable K d p h L t a b := by
  obtain ⟨f,pure,eq⟩ := atom_expansion (products_of_formula List.nodup_range (by simp) small)
  obtain ⟨u,hu,root⟩ := oriented t long
  have wp : 0 < Fintype.card Q := by omega
  have one (i : Atom d t) :
      ∃ e, Route d (mergeWidth (p+h) L) e ∧ Readable e (Fintype.card Q ^ h) (f i) := by
    refine ⟨u i.1,⟨root _,?_⟩,1,Nat.one_le_pow _ _ wp,pure _ _ (hu i.1).1⟩
    rw [← across_card]
    exact (hu i.1).2
  have cnt := (atom_count d t).trans few
  have more := cnt.trans (Nat.pow_le_pow_right wp (Nat.le_add_right p h))
  have cap := Nat.mul_le_mul_right (Fintype.card Q^h) cnt
  rw [← pow_add] at cap
  obtain ⟨l,routed,ex,test⟩ := all_routes eq one wide pos hd more cap
  exact ⟨f,l,pure,eq,routed,ex,route_survives routed ex test,test⟩

theorem collapse_routed_table (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ L h d W : ℕ, let p := 8*k+1; let m := mergeWidth (p+h) L
      1 ≤ L → m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W+12 < w ∧ allowance d t < w^p ∧
          ∀ a b : Fin w, RoutedTable K d p h L t a b := by
  obtain ⟨_,A,k,form⟩ := Chain.collapse small (Path.family_in_vbp K)
  refine ⟨k,fun L h d W pos hd long => ?_⟩
  obtain ⟨w,t,wide,fit,few⟩ := Live.scale A k d (8*k+1) (W+12)
  rw [Nat.choose_self,mul_one] at few
  refine ⟨w,t,wide,few,fun a b => ?_⟩
  obtain ⟨_,tr,cost⟩ := Path.project_formula (branch K (List.range (d+1)) a b) (form _)
  have bound : Formula (entry K (List.range (d+1)) a b) (2^t) := ⟨_,tr,cost.trans fit⟩
  apply formula_routed_table bound _ _ pos long hd
  · rw [Fintype.card_fin]; omega
  · rw [Fintype.card_fin]; exact few.le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
