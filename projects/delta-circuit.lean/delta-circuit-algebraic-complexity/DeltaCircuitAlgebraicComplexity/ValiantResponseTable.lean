import DeltaCircuitAlgebraicComplexity.ValiantSplitProfile

/-! A profile is fixed before the slot coordinates are supplied. At a
branch the same gate address feeds both descendants. This is an identity
of response tables, not a choice of a parse for each nonzero entry. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Mixed
open MvPolynomial

variable {K σ I A B : Type} [Field K]

open scoped Classical in
def schedule (h : ℕ) (p : MvPolynomial σ K) : Levels σ K :=
  if d : Depth p h then (first_split d).choose else fun _ => []

theorem schedule_spec {p : MvPolynomial σ K} {h : ℕ} (d : Depth p h) :
    Valid (schedule h p) h ∧ ∀ (J : Type) (x : J → σ) (l : List J), 2 ≤ l.length →
      read x l p = observe x l (schedule h p) h := by
  rw [schedule, dite_eq_left d]
  exact (first_split d).choose_spec

def packet (x : I → σ) : Profile I → ℕ → MvPolynomial σ K → K
  | .tip i, _, p => read x [i] p
  | .node j a b, h, p =>
    (((schedule h p) j).map fun g =>
      g.weight * (packet x a (h-(j+1)) g.left * packet x b (h-(j+1)) g.right)).sum

private theorem flatten (s : List A) (f : A → List B) (g : B → K) :
    ((s.flatMap f).map g).sum = (s.map fun a => ((f a).map g).sum).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private theorem swap (s : List A) (t : List B) (f : A → B → K) :
    (s.map fun a => (t.map (f a)).sum).sum =
      (t.map fun b => (s.map fun a => f a b).sum).sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

private theorem expand_pairs (s t : List (Profile I)) (j h : ℕ)
    (x : I → σ) (p : MvPolynomial σ K) :
    ((pairs s t (.node j)).map (fun a => packet x a h p)).sum =
      (((schedule h p) j).map fun g => g.weight *
        ((s.map (fun a => packet x a (h-(j+1)) g.left)).sum *
         (t.map (fun b => packet x b (h-(j+1)) g.right)).sum)).sum := by
  rw [pairs, flatten]
  simp only [List.map_map, Function.comp_def, packet]
  have inner (a : Profile I) :
      (t.map fun b => (((schedule h p) j).map fun g =>
        g.weight * (packet x a (h-(j+1)) g.left * packet x b (h-(j+1)) g.right)).sum).sum =
      (((schedule h p) j).map fun g => g.weight *
        (packet x a (h-(j+1)) g.left *
         (t.map (fun b => packet x b (h-(j+1)) g.right)).sum)).sum := by
    rw [swap]
    simp only [List.sum_map_mul_left]
  simp only [inner]
  rw [swap]
  simp only [List.sum_map_mul_left, List.sum_map_mul_right]

private theorem range_total (h : ℕ) (f : ℕ → K) :
    ((List.range h).map f).sum = ∑ j ∈ Finset.range h, f j := by
  induction h with
  | zero => simp
  | succ h ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem table_expansion {p : MvPolynomial σ K} {h : ℕ} (d : Depth p h)
    (x : I → σ) (l : List I) (pos : 0 < l.length) :
    ((shapes h l).map (fun a => packet x a h p)).sum = read x l p := by
  induction h using Nat.strong_induction_on generalizing p l with
  | ind h ih =>
    match l with
    | [] => contradiction
    | [i] => simp [shapes, packet]
    | i::k::is =>
      obtain ⟨ok, eq⟩ := schedule_spec d
      rw [eq _ _ _ (by simp)]
      cases h with
      | zero => simp [shapes, observe]
      | succ h =>
        rw [shapes, flatten, range_total, observe]
        apply Finset.sum_congr rfl
        intro j hj
        have dj := Finset.mem_range.mp hj
        rw [flatten]
        simp only [expand_pairs, show h+1-(j+1) = h-j by omega]
        rw [swap]
        apply congrArg List.sum
        apply List.map_congr_left
        intro g hg
        have child := ok.children j dj g hg
        rw [show h+1-(j+1) = h-j by omega] at child
        unfold value cross
        rw [← List.sum_map_mul_left]
        apply congrArg List.sum
        apply List.map_congr_left
        intro z hz
        have sz := fork_size _ _ hz
        rw [ih (h-j) (by omega) child.1 _ sz.1, ih (h-j) (by omega) child.2 _ sz.2.1]

/-- The profile list uses only the depth bound and the slot list. Neither
the polynomial nor a coordinate assignment participates in choosing it. -/
theorem formula_table {p : MvPolynomial σ K} {b t : ℕ}
    (small : Formula p b) (bound : b ≤ 2^t) (l : List I) (pos : 0 < l.length) :
    (∀ x : I → σ, (l.map x).Nodup →
      p.coeff (powers (l.map x)) =
        ((shapes (4*t+1) l).map fun a => packet x a (4*t+1) p).sum) ∧
    ∀ a ∈ shapes (4*t+1) l,
      a.leaves = l.length ∧ a.longest ≤ 4*t+1 ∧ a.total ≤ (4*t+1)*l.length := by
  refine ⟨fun x distinct => ?_, shape_budget _ _⟩
  rw [table_expansion (small.balance bound) x l pos, read_coeff x l distinct]

end DeltaCircuit.AlgebraicComplexity.Valiant.Mixed
