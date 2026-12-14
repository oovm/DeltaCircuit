import DeltaCircuitAlgebraicComplexity.ValiantSquareGrid

/-! For the open grid, distinct witnesses produce distinct monomials.
A complete record of local choices is feasible precisely when its
coefficient is one. All other coefficients vanish. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
open LocalWitness MvPolynomial Finset

variable {n : ℕ}

abbrev Record (n : ℕ) := Vertex n → Port → Bool

def addr (z : Record n) : Label (Vertex n) Port →₀ ℕ :=
  ∑ v, Finsupp.single (v,z v) 1

theorem degree (z : Record n) : (addr z).degree = (n+1)^2 := by
  simp [addr,map_sum,Finsupp.degree_single,Vertex,pow_two]

theorem read_addr (z : Record n) (v : Vertex n) (u : Port → Bool) :
    addr z (v,u) = if z v = u then 1 else 0 := by
  classical
  have eq : addr z (v,u) = ∑ j : Vertex n, Finsupp.single (j,z j) (1 : ℕ) (v,u) := by
    exact map_sum (Finsupp.applyAddHom (v,u)) (fun j => Finsupp.single (j,z j) (1 : ℕ)) univ
  rw [eq,sum_eq_single_of_mem v (mem_univ _)]
  · simp [Finsupp.single_apply]
  · intro j _ ne
    simp [ne]

theorem addr_injective : Function.Injective (addr (n := n)) := by
  intro x y h
  funext v
  have eq := congrArg (fun d : Label (Vertex n) Port →₀ ℕ => d (v,x v)) h
  simpa [read_addr,eq_comm] using eq

def address (e : Edge n → Bool) := addr (view e)

theorem address_injective : Function.Injective (address (n := n)) :=
  addr_injective.comp view_injective

theorem expand (K : Type) [Field K] (n : ℕ) :
    partition K (wire n) = ∑ e : Edge n → Bool, monomial (address e) (1 : K) := by
  classical
  unfold partition
  have one (e : Edge n → Bool) :
      (∏ v : Vertex n, X (v,value e ∘ wire n v) : MvPolynomial (Label (Vertex n) Port) K) =
        monomial (address e) 1 := by
    rw [address,addr,monomial_sum_one]
    rfl
  simp_rw [one]
  congr 1
  ext e
  simp

open scoped Classical in
theorem coeff (K : Type) [Field K] (d : Label (Vertex n) Port →₀ ℕ) :
    (partition K (wire n)).coeff d = if ∃ e : Edge n → Bool, address e = d then 1 else 0 := by
  classical
  rw [expand,coeff_sum]
  split
  · rename_i h
    obtain ⟨e,rfl⟩ := h
    rw [sum_eq_single_of_mem e (mem_univ _)]
    · simp
    · intro f _ ne
      simp [coeff_monomial,show address f ≠ address e from fun eq => ne (address_injective eq)]
  · rename_i h
    push Not at h
    exact sum_eq_zero fun e _ => by simp [coeff_monomial,h e]

open scoped Classical in
theorem record_read (K : Type) [Field K] (z : Record n) :
    (partition K (wire n)).coeff (addr z) =
      if ∃ e : Edge n → Bool, view e = z then 1 else 0 := by
  simp only [coeff,address,addr_injective.eq_iff]

theorem support_size (K : Type) [Field K] (n : ℕ) :
    (partition K (wire n)).support.card = 2^(2*n*(n+1)) := by
  classical
  have eq : (partition K (wire n)).support = univ.image (address (n := n)) := by
    ext d
    simp [mem_support_iff,coeff]
  rw [eq,card_image_of_injective _ address_injective,card_univ]
  simp [Edge,mul_assoc]

end DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
