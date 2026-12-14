import DeltaCircuitAlgebraicComplexity.ValiantCutSigns

/-! One coefficient query can carry several independently oriented cuts.
Only internal chain states use the encoding. Both endpoints are arbitrary. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.EdgeProbe
open Mixed Profile Finset
open scoped Classical

variable {R Q W K : Type} [Field K] {d : ℕ} {g : R → Cut}

abbrev Bundle (Q : Type) (d : ℕ) (g : R → Cut) :=
  ∀ j, Word Q (boundary (g j) d)

abbrev Out (Q : Type) (d : ℕ) (g : R → Cut) (c : Cut) :=
  ∀ j, Word Q (rowLeaks (boundary (g j) d) (g j) c)

abbrev Back (Q : Type) (d : ℕ) (g : R → Cut) (c : Cut) :=
  ∀ j, Word Q (colLeaks (boundary (g j) d) (g j) c)

def pack (d : ℕ) (enc : (R → Q) ↪ W) (a b : W) (z : R → ℕ → Q × Q) (i : ℕ) : W × W :=
  (if i = d then a else enc (fun k => (z k i).1),
   if i = 0 then b else enc (fun k => (z k i).2))

def query (enc : (R → Q) ↪ W) (u : Q) (a b : W) (x y : Bundle Q d g) :=
  pack d enc a b (fun k => read u u (g k) (x k) (y k))

theorem exact_table (K : Type) [Field K] (enc : (R → Q) ↪ W) (u : Q)
    (a b : W) (x y : Bundle Q d g) :
    target K (List.range (d+1)) a b (query enc u a b x y) = if x = y then 1 else 0 := by
  have iff : wires (query enc u a b x y) (List.range (d+1)) a b ↔ x = y := by
    rw [wires_range]
    constructor
    · rintro ⟨_,_,links⟩
      funext k
      funext ⟨i,h⟩
      have lt := mem_range.mp (mem_filter.mp h).1
      have he := links i lt
      simp only [query,pack,ite_eq_right (Nat.succ_ne_zero i),ite_eq_right lt.ne] at he
      have v := congrFun (enc.injective he) k
      cases ho : g k i <;> simp [read,port,h,ho] at v <;> first | exact v | exact v.symm
    · rintro rfl
      refine ⟨by simp [query,pack],by simp [query,pack],?_⟩
      intro i hi
      simp [query,pack,hi.ne,read,port]
  simp [target,iff]

variable {c : Cut} {l : List (List ℕ)} {f : (ℕ → Var ℕ W) → K}

def simulate (enc : (R → Q) ↪ W) (u : Q) (a b : W) (c : Cut)
    (v : Out Q d g c) (w : Back Q d g c) (x y : Bundle Q d g) :=
  pick (pack d enc a b (fun k => recover u u (g k) c (v k) (w k) (x k) (y k)))

theorem local_simulation (enc : (R → Q) ↪ W) (u : Q) (a b : W)
    (v : Out Q d g c) (w : Back Q d g c) :
    Local c (simulate enc u a b c v w) := by
  intro i
  constructor <;> intro h x y z <;> simp [simulate,pick,pack,recover,h]

variable [Fintype R] [Fintype Q]

def expense (d : ℕ) (g : R → Cut) (c : Cut) :=
  ∑ k, loss (boundary (g k) d) (g k) c

def width (d : ℕ) (g : R → Cut) := ∑ k, (boundary (g k) d).card

theorem bundle_card (Q : Type) [Fintype Q] (d : ℕ) (g : R → Cut) :
    Fintype.card (Bundle Q d g) = Fintype.card Q ^ width d g := by
  simp only [Bundle,Word,Fintype.card_pi,Finset.prod_const,card_univ,Fintype.card_coe,
    width,Finset.prod_pow_eq_pow_sum]

theorem rank_budget (enc : (R → Q) ↪ W) (u : Q) (a b : W)
    (hf : Factored l f) (ok : BlockCut.Respects c l) (d : ℕ) (g : R → Cut) :
    Separated (fun x y : Bundle Q d g => f (pick (query enc u a b x y)))
      (Fintype.card Q ^ expense d g c) := by
  let r := fun x : Bundle Q d g => fun k => sendRow (g k) c (x k)
  let s := fun y : Bundle Q d g => fun k => sendCol (g k) c (y k)
  let zero : Bundle Q d g := fun _ _ => u
  have h := coded (g := fun v w x y => f (simulate enc u a b c v w x y)) r s
    (fun v w => BlockCut.product (local_simulation enc u a b v w) zero zero hf ok)
  have cost : Fintype.card (Out Q d g c) * Fintype.card (Back Q d g c) =
      Fintype.card Q ^ expense d g c := by
    simp only [Out,Back,Word,Fintype.card_pi,Finset.prod_const,card_univ,Fintype.card_coe,
      Finset.prod_pow_eq_pow_sum,expense,loss,Finset.sum_add_distrib,pow_add]
  rw [cost] at h
  simpa only [r,s,simulate,recovered,query] using h

theorem simultaneous {J : Type} [Fintype J] (enc : (R → Q) ↪ W) (u : Q)
    (a b : W) (g : R → Cut) (blocks : J → List (List ℕ))
    (terms : J → (ℕ → Var ℕ W) → K) (cuts : J → Cut)
    (locality : ∀ j, Factored (blocks j) (terms j))
    (ok : ∀ j, BlockCut.Respects (cuts j) (blocks j))
    (eq : ∀ z, target K (List.range (d+1)) a b z = ∑ j, terms j (pick z)) :
    Fintype.card Q ^ width d g ≤ ∑ j, Fintype.card Q ^ expense d g (cuts j) := by
  let M := fun j (x y : Bundle Q d g) => terms j (pick (query enc u a b x y))
  have sep (s : Finset J) : Separated (fun x y => ∑ j ∈ s, M j x y)
      (∑ j ∈ s, Fintype.card Q ^ expense d g (cuts j)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Separated.zero (X := Bundle Q d g) (Y := Bundle Q d g) (K := K))
    | @insert j s hj ih =>
      simp only [sum_insert hj]
      exact (rank_budget enc u a b (locality j) (ok j) d g).add ih
  have le := (sep univ).rank_le
  have id : Matrix.of (fun x y => ∑ j, M j x y) = (1 : Matrix (Bundle Q d g) (Bundle Q d g) K) := by
    ext x y
    rw [Matrix.of_apply,Matrix.one_apply]
    refine (eq (query enc u a b x y)).symm.trans ?_
    rw [exact_table]
    by_cases h : x = y <;> simp [h]
  rw [id,Matrix.rank_one,bundle_card] at le
  exact le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.EdgeProbe
