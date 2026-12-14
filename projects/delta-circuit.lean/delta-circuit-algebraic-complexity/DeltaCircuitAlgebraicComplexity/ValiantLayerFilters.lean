import DeltaCircuitAlgebraicComplexity.ValiantLayerSharp

/-! Exact width and errors for sums of independently filtered programs.
No layer order, equation, state alphabet or endpoints have to be shared. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.LayerProgram
open MvPolynomial Finset Address Matrix

variable {K A : Type} [Field K] [Fintype A] {n r W V : ℕ}

theorem exact_width (K : Type) [Field K] (n r : ℕ) :
    Term r (squareEntry K n) ↔ n+1 ≤ r := by
  constructor
  · intro t
    apply term_width t
    have eq : table (squareEntry K n) = 1 := by
      ext x y
      simp [table,Address.read,Matrix.one_apply]
    simp [eq,Index,Word]
  · intro le
    refine ⟨n+1,le,labels K _ id,slots n,0,0,List.Perm.refl _,?_⟩
    have lab : (labels K (Slot n) (id : Fin (n+1) → Fin (n+1))).form = X := by
      funext j
      rcases j with ⟨i,a,b⟩
      simp [Labels.form,labels,Compressed.pair,ite_mul]
    rw [run,lab,bind₁_X_left,squareEntry]
    rfl

def filtered (p : MvPolynomial (Vars n) K) (T : Check K n W) (x y : Index n) : K :=
  if Finsupp.weight T.weight (addr x y) = T.level then table p x y else 0

theorem Term.filtered_split {p : MvPolynomial (Vars n) K} (h : Term r p) (T : Check K n W) :
    Split (filtered p T) (r^(n+1)*((n+2)*W+1)) := by
  obtain ⟨B,inst,f,g,c,e⟩ := h.sharp
  let L := (n+2)*W+1
  let col : Index n → Fin L := fun x => ⟨color T x,Nat.lt_succ_of_le (color_le T x)⟩
  refine ⟨B × Fin L,inferInstance,
    fun i x => if col x = i.2 then f i.1 x else 0,
    fun i y => if col y = i.2 then g i.1 y else 0,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ c
  intro x y
  have same : Finsupp.weight T.weight (addr x y) = T.level ↔ col y = col x :=
    (same_color T x y).trans (eq_comm.trans ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩)
  simp only [filtered,same,e,Fintype.sum_prod_type,ite_mul,zero_mul]
  by_cases h : col y = col x <;> simp [mul_ite,h]

theorem sum_rank (p : A → MvPolynomial (Vars n) K) (h : ∀ i, Term r (p i)) :
    (table (∑ i, p i)).rank ≤ Fintype.card A * r^(n+1) := by
  apply Split.rank_le
  have s := split_sum (fun i x y => table (p i) x y) (fun i => (h i).sharp)
  simpa only [table,Matrix.of_apply,coeff_sum] using s

theorem filtered_errors (p : A → MvPolynomial (Vars n) K) (h : ∀ i, Term r (p i))
    (T : A → Check K n W) (outer : Check K n V) (q : MvPolynomial (Vars n) K)
    (eq : ∀ x y, table q x y = ∑ i, filtered (p i) (T i) x y) :
    (n+1)^(n+1) ≤ ((n+2)*V+1) * (Fintype.card A * (r^(n+1)*((n+2)*W+1))) +
      (outer.errors q).card := by
  have s := split_sum (fun i => filtered (p i) (T i)) (fun i => (h i).filtered_split (T i))
  have bound : (table q).rank ≤ Fintype.card A * (r^(n+1)*((n+2)*W+1)) := by
    apply Split.rank_le
    simp_rw [eq]
    exact s
  exact (rank_errors outer q).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.LayerProgram
