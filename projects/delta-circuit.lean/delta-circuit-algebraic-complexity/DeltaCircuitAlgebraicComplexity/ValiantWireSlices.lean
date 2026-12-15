import DeltaCircuitAlgebraicComplexity.ValiantWireOrientation

/-! A row-wise obstruction for products that isolate one column block.
The isolated factor may inspect every row block except the matching one. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Slices
open Finset Matrix
open scoped Classical

variable {K Q J I : Type} [Field K] [Fintype Q] [Fintype J] [Fintype I]

def forced (u : I → Q → K) (q : Q) : Prop :=
  ∀ f : Q → K, (∀ i, ∑ a, u i a * f a = 0) → f q = 0

omit [Fintype J] in
theorem forced_count (u : I → Q → K) :
    (univ.filter (forced u)).card ≤ Fintype.card I := by
  let B := univ.filter (forced u)
  let M : Matrix I ↥B K := Matrix.of fun i a => u i a.val
  have inj : Function.Injective M.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    let f : Q → K := fun a => if h : a ∈ B then v ⟨a,h⟩ else 0
    have ker (i : I) : ∑ a, u i a * f a = 0 := by
      have eq : ∑ a ∈ B, u i a * f a = ∑ a, u i a * f a := by
        refine sum_subset (subset_univ B) fun a _ ha => ?_
        simp [f,ha]
      rw [← eq, ← sum_attach B]
      simpa [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,M,f,Finset.univ_eq_attach] using
        congrFun hv i
    funext a
    have h := (mem_filter.mp a.property).2 f ker
    simpa [f,a.property] using h
  simpa only [Module.finrank_pi,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective inj

abbrev Rest (J Q : Type) (j : J) := {k : J // k ≠ j} → Q

def away (j : J) (x : J → Q) : Rest J Q j := fun k => x k.val

omit [Fintype I] in
theorem split_sum (j : J) (f : (J → Q) → K) :
    ∑ x, f x = ∑ z : Rest J Q j, ∑ a : Q, f ((Equiv.piSplitAt j (fun _ => Q)).symm (a,z)) := by
  let e := Equiv.piSplitAt j (fun _ => Q)
  rw [← Equiv.sum_comp e.symm f,Fintype.sum_prod_type,sum_comm]

omit [Fintype I] [Fintype J] [Fintype Q] in
theorem split_back (j : J) (a : Q) (z : Rest J Q j) :
    let y := (Equiv.piSplitAt j (fun _ => Q)).symm (a,z)
    y j = a ∧ away j y = z := by
  exact Prod.mk.inj ((Equiv.piSplitAt j (fun _ => Q)).apply_symm_apply (a,z))

theorem kill (j : J) (u : Q → K) (v : Rest J Q j → K) (f : J → Q → K)
    (ker : ∑ a, u a * f j a = 0) :
    (∑ y : J → Q, u (y j) * v (away j y) * ∏ k, f k (y k)) = 0 := by
  rw [split_sum j]
  refine sum_eq_zero fun z _ => ?_
  let R := ∏ k : {k : J // k ≠ j}, f k.val (z k)
  have hold (y : J → Q) (h : away j y = z) : ∏ k, f k (y k) = f j (y j) * R := by
    rw [← mul_prod_erase univ _ (mem_univ j)]
    congr 1
    rw [prod_subtype (univ.erase j) (p := fun k => k ≠ j) (by simp)]
    exact prod_congr rfl fun k _ => congrArg (f k.val) (congrFun h k)
  refine Eq.trans ?_ (show (∑ a, u a * f j a) * (v z * R) = 0 by rw [ker,zero_mul])
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  obtain ⟨ha,hz⟩ := split_back j a z
  rw [hold _ hz,ha,hz]
  ring

variable (d : I → J)
  (u : (i : I) → Rest J Q (d i) → Q → K)
  (v : (i : I) → (J → Q) → Rest J Q (d i) → K)

def group (j : J) (z : Rest J Q j) (i : {i : I // d i = j}) : Q → K :=
  u i.val (fun k => z ⟨k.val,fun e => k.property (e.trans i.property.symm)⟩)

theorem covered (eq : ∀ x y : J → Q, (if x = y then (1 : K) else 0) =
    ∑ i, u i (away (d i) x) (y (d i)) * v i x (away (d i) y)) (x : J → Q) :
    ∃ j, forced (group d u j (away j x)) (x j) := by
  by_contra! h
  simp only [forced,not_forall] at h
  choose f hf using h
  have ker (j : J) : (∀ i, ∑ a, group d u j (away j x) i a * f j a = 0) ∧ f j (x j) ≠ 0 :=
    ⟨(hf j).choose,(hf j).choose_spec⟩
  have test : (∏ j, f j (x j)) = 0 := by
    calc
      _ = ∑ y : J → Q, (if x = y then (1 : K) else 0) * ∏ k, f k (y k) := by simp
      _ = 0 := by
        simp_rw [eq x,sum_mul]
        rw [sum_comm]
        exact sum_eq_zero fun i _ => kill (d i) (u i (away (d i) x)) (v i x) f
          ((ker (d i)).1 ⟨i,rfl⟩)
  exact (prod_ne_zero_iff.mpr fun j _ => (ker j).2) test

theorem cover_cost (cover : ∀ x : J → Q, ∃ j, forced (group d u j (away j x)) (x j)) :
    Fintype.card Q ≤ Fintype.card I := by
  by_cases zero : Fintype.card Q = 0
  · omega
  have pos := Nat.pos_of_ne_zero zero
  let A (j : J) (x : J → Q) : ℕ := if forced (group d u j (away j x)) (x j) then 1 else 0
  have row (x : J → Q) : 1 ≤ ∑ j, A j x := by
    obtain ⟨j,h⟩ := cover x
    exact (show 1 ≤ A j x by simp [A,h]).trans (single_le_sum (f := fun j => A j x)
      (fun _ _ => Nat.zero_le _) (mem_univ j))
  have nz : 0 < Fintype.card J := by
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp pos
    obtain ⟨j,_⟩ := cover (fun _ => a)
    exact Fintype.card_pos_iff.mpr ⟨j⟩
  let N := (Fintype.card Q) ^ (Fintype.card J - 1)
  have col (j : J) : (∑ x, A j x) ≤ N * Fintype.card {i : I // d i = j} := by
    have size : Fintype.card (Rest J Q j) = N := by
      simp [Rest,N,Fintype.card_subtype_compl]
    let e := Equiv.piSplitAt j (fun _ => Q)
    rw [← Equiv.sum_comp e.symm (A j),Fintype.sum_prod_type,sum_comm]
    refine (sum_le_sum (g := fun _ => Fintype.card {i : I // d i = j}) ?_).trans_eq ?_
    · intro z _
      refine Eq.trans_le ?_ (forced_count (group d u j z))
      rw [card_filter]
      apply sum_congr rfl
      intro a _
      obtain ⟨ha,hz⟩ := split_back j a z
      unfold A e
      rw [ha,hz]
    · simp [size]
  have count : (∑ j, Fintype.card {i : I // d i = j}) = Fintype.card I := by
    simp_rw [Fintype.card_subtype,card_filter]
    rw [sum_comm]
    simp
  have bound := sum_le_sum (s := univ) fun x _ => row x
  rw [sum_comm] at bound
  have result := bound.trans (sum_le_sum fun j _ => col j)
  rw [← mul_sum,count] at result
  simp only [sum_const,card_univ,smul_eq_mul,mul_one,Fintype.card_fun] at result
  apply Nat.le_of_mul_le_mul_left _ (show 0 < N from pow_pos pos _)
  refine Eq.trans_le ?_ result
  unfold N
  rw [← pow_succ,Nat.sub_add_cancel nz]

theorem lower (eq : ∀ x y : J → Q, (if x = y then (1 : K) else 0) =
    ∑ i, u i (away (d i) x) (y (d i)) * v i x (away (d i) y)) :
    Fintype.card Q ≤ Fintype.card I :=
  cover_cost d u (covered d u v eq)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Slices
