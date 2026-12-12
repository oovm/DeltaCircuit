import DeltaCircuitAlgebraicComplexity.ValiantFormulaDepth
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Abel

/-! Mixed probes indexed by slots. A slot assignment is applied only after
the ordered partitions are chosen. This keeps the splitting patterns
independent of the entries at which the response table is read. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Mixed
open MvPolynomial

variable {K σ I : Type} [Field K]

def read (x : I → σ) : List I → MvPolynomial σ K → K
  | [], p => constantCoeff p
  | i::is, p => read x is (pderiv (x i) p)

def powers : List σ → (σ →₀ ℕ)
  | [] => 0
  | i::is => powers is + Finsupp.single i 1

theorem powers_zero {l : List σ} {i : σ} (hi : i ∉ l) : powers l i = 0 := by
  classical
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    simp [powers, ih hi.2, Ne.symm hi.1]

/-- With distinct coordinates this reads an actual coefficient, in every
characteristic. Repeated coordinates would introduce multiplicities. -/
theorem read_coeff (x : I → σ) (l : List I) (h : (l.map x).Nodup)
    (p : MvPolynomial σ K) : read x l p = p.coeff (powers (l.map x)) := by
  induction l generalizing p with
  | nil => exact constantCoeff_eq _
  | cons i l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [read, ih h.2, coeff_pderiv, powers_zero h.1, List.map_cons, powers]
    simp

variable (x : I → σ) (l : List I) (p q : MvPolynomial σ K)

@[simp] theorem read_add : read x l (p+q) = read x l p + read x l q := by
  induction l generalizing p q with
  | nil => exact map_add _ _ _
  | cons i l ih => rw [read, map_add, ih, read, read]

@[simp] theorem read_sub : read x l (p-q) = read x l p - read x l q := by
  induction l generalizing p q with
  | nil => exact map_sub _ _ _
  | cons i l ih => rw [read, map_sub, ih, read, read]

@[simp] theorem read_zero : read x l (0 : MvPolynomial σ K) = 0 := by
  induction l with
  | nil => exact map_zero _
  | cons i l ih => rw [read, map_zero, ih]

theorem read_atom (hp : Atom p) (hl : 2 ≤ l.length) : read x l p = 0 := by
  classical
  match l with
  | [] | [_] => simp at hl
  | i::j::ls =>
    rcases hp with ⟨c, rfl⟩ | ⟨k, rfl⟩
    · rw [read, pderiv_C, read_zero]
    · rw [read, read, pderiv_X, Pi.single_apply]
      split <;> simp

abbrev Parts (I : Type) := List I × List I

/-- Both sides receive a probe. Multiplicities are retained by using lists. -/
def forks : List I → List (Parts I)
  | [] => []
  | i::l =>
    if l.isEmpty then [] else
      ([i],l) :: (l,[i]) ::
        ((forks l).map (fun z => (i::z.1,z.2)) ++
          (forks l).map (fun z => (z.1,i::z.2)))

def cross (x : I → σ) (l : List I) (p q : MvPolynomial σ K) :=
  ((forks l).map (fun z => read x z.1 p * read x z.2 q)).sum

theorem read_mul (hl : l ≠ []) :
    read x l (p*q) = read x l p * constantCoeff q +
      constantCoeff p * read x l q + cross x l p q := by
  induction l generalizing p q with
  | nil => contradiction
  | cons i l ih =>
    by_cases he : l = []
    · subst l
      simp [read, forks, cross]
      ac_rfl
    have ne : l.isEmpty = false := by cases l <;> simp_all
    rw [read, pderiv_mul, read_add, ih _ _ he, ih _ _ he]
    simp only [cross, forks, ne, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      List.map_append, List.map_map, Function.comp_def, List.sum_cons, List.sum_append, read]
    abel

theorem fork_count (hl : l ≠ []) : (forks l).length + 2 = 2^l.length := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    by_cases he : l = []
    · subst l; rfl
    have ne : l.isEmpty = false := by cases l <;> simp_all
    specialize ih he
    simp only [forks, ne, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_append, List.length_map, pow_succ]
    omega

theorem fork_size (z : Parts I) (mem : z ∈ forks l) :
    0 < z.1.length ∧ 0 < z.2.length ∧ z.1.length + z.2.length = l.length := by
  induction l generalizing z with
  | nil => simp [forks] at mem
  | cons i l ih =>
    rw [forks] at mem
    split at mem
    · contradiction
    next h =>
      have pos : 0 < l.length := by cases l <;> simp_all
      simp only [List.mem_cons, List.mem_append, List.mem_map] at mem
      rcases mem with rfl | rfl | (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · simp; omega
      · simp; omega
      · have := ih _ hu
        simp only [List.length_cons]
        omega
      · have := ih _ hu
        simp only [List.length_cons]
        omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Mixed
