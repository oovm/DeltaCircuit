import DeltaCircuitAlgebraicComplexity.ValiantBranchFactors

/-! A menu of vertex cuts visited by every order of the selected variables. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open MvPolynomial Finset
open scoped Classical

variable {V σ K : Type} [Field K] {b : ℕ} {S : Pool σ K}

/-- Every chain of adding one vertex at a time has already visited the menu.
The second rule uses all possible last vertices, not an order chosen in advance. -/
inductive Passed (menu : Finset (Finset V)) : Finset V → Prop
  | atCut {T} (mem : T ∈ menu) : Passed menu T
  | later {T : Finset V} (large : 2 ≤ T.card)
      (prev : ∀ v ∈ T, Passed menu (T.erase v)) : Passed menu T

variable {menu : Finset (Finset V)} {T : Finset V}

theorem Passed.large (h : Passed menu T) (wide : ∀ U ∈ menu, 2 ≤ U.card) :
    2 ≤ T.card := by
  cases h with
  | atCut e => exact wide _ e
  | later l _ => exact l

theorem stock (run : Budget.Run (Step .branch) {p | Atom p} S b) :
    ∃ G : Finset (MvPolynomial σ K), G.card ≤ b ∧ ∀ p ∈ S, Atom p ∨ p ∈ G := by
  induction run with
  | initial => exact ⟨∅,by simp,fun _ h => .inl h⟩
  | @extend S _ n _ _ e ih =>
    obtain ⟨G,cost,all⟩ := ih
    have extra (q : MvPolynomial σ K) :
        ∃ H : Finset (MvPolynomial σ K), H.card ≤ n+1 ∧
          ∀ p ∈ insert q S, Atom p ∨ p ∈ H := by
      refine ⟨insert q G,(card_insert_le ..).trans (Nat.add_le_add_right cost 1),?_⟩
      rintro p (rfl | old)
      · exact .inr (mem_insert_self ..)
      · exact (all p old).imp_right (fun h => mem_insert_of_mem h)
    cases e <;> exact extra _

abbrev Index (G : Finset (MvPolynomial σ K)) (menu : Finset (Finset V)) := ↥G × ↥menu

variable {G : Finset (MvPolynomial σ K)} (a : σ → V)

def cut (i : Index G menu) := i.2.val

def left (i : Index G menu) := probe a (cut i) i.1.val

def Covered (G : Finset (MvPolynomial σ K)) (menu : Finset (Finset V))
    (p : MvPolynomial σ K) : Prop :=
  ∀ T, Passed menu T →
    Factors a (cut (G := G) (menu := menu)) (left a) T (probe a T p)

theorem covered_atom (wide : ∀ U ∈ menu, 2 ≤ U.card)
    {p : MvPolynomial σ K} (h : Atom p) : Covered a G menu p := by
  intro T passed
  rw [show probe a T p = 0 from funext (fun z => probe_atom a T p z h (passed.large wide))]
  exact Factors.zero

theorem covered_mul (wide : ∀ U ∈ menu, 2 ≤ U.card)
    {p q : MvPolynomial σ K} (x : Covered a G menu p) (h : Atom q)
    (avail : Atom (p*q) ∨ p*q ∈ G) : Covered a G menu (p*q) := by
  rcases avail with atom | mem
  · exact covered_atom a wide atom
  intro T passed
  cases passed with
  | atCut hit => exact Factors.here (L := left a) (side := cut) (⟨p*q,mem⟩,⟨T,hit⟩)
  | later large prev =>
    rcases h with ⟨b,rfl⟩ | ⟨j,rfl⟩
    · rw [show probe a T (p*C b) = _ from funext (probe_scale a T p · b)]
      exact (x T (.later large prev)).scale b
    · by_cases hj : a j ∈ T
      · have eq : probe a T (p*X j) = fun z => probe a (T.erase (a j)) p z * z j := by
          funext z
          rw [probe_extend,ite_eq_left hj]
        rw [eq]
        exact (x _ (prev _ hj)).extend hj
      · have eq : probe a T (p*X j) = 0 := by
          funext z
          rw [probe_extend,ite_eq_right hj]
          rfl
        rw [eq]
        exact Factors.zero

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
