import DeltaCircuitAlgebraicComplexity.ValiantNetworkLeg

/-! Each slot evaluates its private matrix of coefficients, while the
terminal maps retain the exposed indices. The resulting tensor is the
original decoder with one fixed output basis vector at each slot. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Mixed Terminal

variable {d : ℕ} {Q K : Type} [Field K]

open scoped Classical in
def pad (a : Q) (f : Table d Q K) : Tensor (Site d) Q K :=
  fun y => if ∀ i, y (.inl i) = a then f (fun p => y (.inr p)) else 0

open scoped Classical in
def decoder (d : ℕ) (a b : Q) (g : Group ℕ Q K) :
    Site d → g.tree.Labels × Assignment d Q → Q → K
  | .inl i, r, v => if v = a then Profile.factor i.val g.tree g.rules r.1
      (pick (Terminal.read a b r.2) i.val) else 0
  | .inr p, r, v => if r.2 p = v then 1 else 0

def coeff (a b : Q) (g : Group ℕ Q K) (r : g.tree.Labels) (x : Assignment d Q) :=
  ((List.range (d+1)).map fun i => Profile.factor i g.tree g.rules r
    (pick (Terminal.read a b x) i)).prod

open scoped Classical in
theorem slot_product (a b : Q) (g : Group ℕ Q K) (r : g.tree.Labels)
    (x : Assignment d Q) (y : Site d → Q) (ord : g.tree.slots.Perm (List.range (d+1))) :
    (∏ i : Fin (d+1), decoder d a b g (.inl i)
      (addresses d g.tree r (.inl i), legs d a x (.inl i)) (y (.inl i))) =
      if ∀ i, y (.inl i) = a then coeff a b g r x else 0 := by
  classical
  let f (i : ℕ) := Profile.factor i g.tree g.rules r (pick (Terminal.read a b x) i)
  have term (i : Fin (d+1)) :
      decoder d a b g (.inl i) (addresses d g.tree r (.inl i), legs d a x (.inl i))
        (y (.inl i)) = if y (.inl i) = a then f i.val else 0 := by
    have hi : i.val ∈ g.tree.slots := ord.mem_iff.mpr (List.mem_range.mpr i.isLt)
    simp only [decoder, factor_addresses _ _ _ _ hi, f, pick, legs_slot]
  simp_rw [term]
  have e : (∏ i : Fin (d+1), f i.val) = coeff a b g r x := by
    rw [Fin.prod_univ_eq_prod_range, ← List.toFinset_range, List.prod_toFinset f List.nodup_range]
    rfl
  rw [Fintype.prod_ite_zero, e]
  by_cases h : ∀ i, y (.inl i) = a <;> simp only [h, ↓reduceIte]

open scoped Classical in
theorem port_product (a b : Q) (g : Group ℕ Q K) (r : g.tree.Labels)
    (x : Assignment d Q) (y : Site d → Q) :
    (∏ p : Port d, decoder d a b g (.inr p)
      (addresses d g.tree r (.inr p), legs d a x (.inr p)) (y (.inr p))) =
      if x = (fun p => y (.inr p)) then 1 else 0 := by
  classical
  simp only [decoder, legs_port]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff]

theorem contract_eq [Fintype Q] (a b : Q) (g : Group ℕ Q K)
    (ord : g.tree.slots.Perm (List.range (d+1))) :
    action (input K d a g.tree) (decoder d a b g) = pad a (expose d a b g) := by
  classical
  funext y
  rw [input_eq, action_array, Fintype.sum_prod_type]
  have step (r : g.tree.Labels) (x : Assignment d Q) :
      (∏ i, decoder d a b g (i : Site d)
        (pair (addresses d g.tree) (legs d a) (r,x) i) (y i)) =
        (if ∀ i, y (.inl i) = a then coeff a b g r x else 0) *
        (if x = (fun p => y (.inr p)) then 1 else 0) := by
    rw [Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) (slot_product a b g r x y ord) (port_product a b g r x y)
  simp_rw [step]
  by_cases h : ∀ i, y (.inl i) = a
  · simp [h, pad, expose, Group.table, localSum, coeff, mul_ite]
  · simp [pad, h]

theorem expose_restriction [Fintype Q] (a b : Q) (g : Group ℕ Q K)
    (ord : g.tree.slots.Perm (List.range (d+1))) :
    Restricts (input K d a g.tree) (pad a (expose d a b g)) :=
  ⟨decoder d a b g, contract_eq a b g ord⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
