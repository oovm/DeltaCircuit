import DeltaCircuitAlgebraicComplexity.ValiantLocalExpansion

/-! A path with prescribed endpoints. A slot labels an entire matrix;
the two state labels select one variable of that matrix. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain
open MvPolynomial

variable {I Q : Type} [Fintype Q] [DecidableEq Q]

abbrev Var (I Q : Type) := I × Q × Q

/-- Slot order runs from the requested output back to the input. -/
def entry (K : Type) [Field K] : List I → Q → Q → MvPolynomial (Var I Q) K
  | [], a, b => if a = b then 1 else 0
  | i::l, a, b => ∑ j, entry K l a j * X (i,j,b)

def wires (e : I → Q × Q) : List I → Q → Q → Prop
  | [], a, b => a = b
  | i::l, a, b => (e i).2 = b ∧ wires e l a (e i).1

variable (K : Type) [Field K]

private def route (i : I) (z : Path.Edge Q) : MvPolynomial (Var I Q) K :=
  if z.2.2 = 2 then X (i,z.1,z.2.1) else 0

omit [Fintype Q] [DecidableEq Q] in
private theorem routed (i : I) (z : Path.Edge Q) : Atom (route K i z) := by
  unfold route
  split
  · exact .inr ⟨_,rfl⟩
  · exact .inl ⟨0, by simp⟩

/-- One simultaneous dynamic program supplies every possible output. -/
theorem run (l : List I) (a : Q) :
    ∃ S : Pool (Var I Q) K, Path.Run S (l.length * (Fintype.card Q * (Fintype.card Q * 7))) ∧
      ∀ b, entry K l a b ∈ S := by
  induction l with
  | nil =>
    rw [List.length_nil, Nat.zero_mul]
    refine ⟨_, .initial, fun b => ?_⟩
    rw [entry]
    split
    · exact Or.inl ⟨1, by simp⟩
    · exact Or.inl ⟨0, by simp⟩
  | cons i l ih =>
    obtain ⟨_, prev, all⟩ := ih
    obtain ⟨T, next, _, out⟩ :=
      Path.layer prev _ all (route K i) (routed K i) Finset.univ
    rw [List.length_cons, Nat.succ_mul]
    refine ⟨T, next, fun b => ?_⟩
    simpa [Path.advance, Path.term, route, entry] using out b (Finset.mem_univ _)

theorem branch (l : List I) (a b : Q) :
    Computes .branch (entry K l a b)
      (l.length * (Fintype.card Q * (Fintype.card Q * 7))) := by
  obtain ⟨S, prog, out⟩ := run K l a
  exact ⟨S, _, prog, out b, le_rfl⟩

theorem absent {i : I} (l : List I) (hi : i ∉ l) (a b u v : Q) :
    pderiv (i,u,v) (entry K l a b) = 0 := by
  induction l generalizing b with
  | nil => rw [entry]; split <;> simp
  | cons j l ih =>
    rw [List.mem_cons, not_or] at hi
    rw [entry, map_sum]
    apply Finset.sum_eq_zero
    intro k _
    have dis : (j,k,b) ≠ (i,u,v) := fun eq => hi.1 (congrArg Prod.fst eq.symm)
    rw [pderiv_mul, ih hi.2, pderiv_X_of_ne dis, zero_mul, mul_zero, add_zero]

theorem peel {i : I} (l : List I) (hi : i ∉ l) (a b u v : Q) :
    pderiv (i,u,v) (entry K (i::l) a b) = if v = b then entry K l a u else 0 := by
  classical
  rw [entry, map_sum, Finset.sum_eq_single u]
  · rw [pderiv_mul, absent K l hi, zero_mul, zero_add]
    by_cases h : v = b
    · subst b
      simp
    · have dis : (i,u,b) ≠ (i,u,v) := by simp [Ne.symm h]
      rw [pderiv_X_of_ne dis, mul_zero, ite_eq_right h]
  · intro j _ ne
    have dis : (i,j,b) ≠ (i,u,v) := by simp [ne]
    rw [pderiv_mul, absent K l hi, pderiv_X_of_ne dis, zero_mul, mul_zero, add_zero]
  · simp

def pick (e : I → Q × Q) (i : I) : Var I Q := (i,e i)

open scoped Classical in
theorem response (l : List I) (nd : l.Nodup) (a b : Q) (e : I → Q × Q) :
    Mixed.read (pick e) l (entry K l a b) =
      if wires e l a b then 1 else 0 := by
  classical
  induction l generalizing b with
  | nil =>
    rw [Mixed.read, entry, wires]
    split <;> simp_all
  | cons i l ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    rw [Mixed.read, show pick e i = (i,(e i).1,(e i).2) from rfl, peel K l fresh, wires]
    by_cases h : (e i).2 = b
    · rw [ite_eq_left h, ih rest]
      simp [h]
    · rw [ite_eq_right h, Mixed.read_zero]
      simp [h]

omit [Fintype Q] [DecidableEq Q] in
theorem pick_nodup (l : List I) (nd : l.Nodup) (e : I → Q × Q) :
    (l.map (pick e)).Nodup :=
  nd.map (fun _ _ eq => congrArg Prod.fst eq)

open scoped Classical in
theorem coefficient (l : List I) (nd : l.Nodup) (a b : Q) (e : I → Q × Q) :
    (entry K l a b).coeff (Mixed.powers (l.map (pick e))) =
      if wires e l a b then 1 else 0 := by
  rw [← Mixed.read_coeff (pick e) l (pick_nodup l nd e)]
  exact response K l nd a b e

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain
