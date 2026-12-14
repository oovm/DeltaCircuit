import DeltaCircuitAlgebraicComplexity.ValiantChainLayer
import Mathlib.Data.List.FinRange

/-!
Every live edge of a fixed-endpoint matrix product occurs on a path with
coefficient one. Counting these edges gives a lower bound even if a formula
is allowed arbitrary errors outside the prescribed homogeneous layer.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial Finset

variable {K σ I Q : Type} [Field K]

theorem Tree.variable_bound {p : MvPolynomial σ K} {s : ℕ} (h : Tree p s) :
    p.vars.card ≤ s+1 := by
  classical
  induction h with
  | leaf a => rcases a with ⟨c, rfl⟩ | ⟨x, rfl⟩ <;> simp
  | add _ _ l r =>
    exact (card_le_card (vars_add_subset _ _)).trans ((card_union_le _ _).trans (by omega))
  | sub _ _ l r =>
    exact (card_le_card (vars_sub_subset _)).trans ((card_union_le _ _).trans (by omega))
  | mul _ _ l r =>
    exact (card_le_card (vars_mul _ _)).trans ((card_union_le _ _).trans (by omega))

theorem Mixed.powers_degree (l : List σ) : (Mixed.powers l).degree = l.length := by
  induction l with
  | nil => simp [Mixed.powers]
  | cons i l ih => simp [Mixed.powers, ih]

theorem Mixed.powers_pos (l : List σ) (x : σ) (h : x ∈ l) : 0 < Mixed.powers l x := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [Mixed.powers, Finsupp.add_apply]
    rcases List.mem_cons.mp h with rfl | hx
    · simp
    · exact Nat.add_pos_left (ih hx) _

namespace Chain

private theorem keep_wires {e e' : I → Q × Q} {l : List I} {a b : Q}
    (ok : wires e l a b) (eq : ∀ i ∈ l, e' i = e i) : wires e' l a b := by
  induction l generalizing b with
  | nil => exact ok
  | cons i l ih =>
    rw [wires, eq i (by simp)]
    exact ⟨ok.1, ih ok.2 (fun j hj => eq j (by simp [hj]))⟩

private theorem route_exists (l : List I) (nd : l.Nodup) (ne : l ≠ []) (a b : Q) :
    ∃ e, wires e l a b := by
  classical
  induction l generalizing b with
  | nil => contradiction
  | cons i l ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    by_cases hl : l = []
    · subst l
      exact ⟨fun _ => (a,b), rfl, rfl⟩
    obtain ⟨e, he⟩ := ih rest hl a
    refine ⟨Function.update e i (a,b), ?_⟩
    rw [wires, Function.update_self]
    exact ⟨rfl, keep_wires he (fun j hj =>
      Function.update_of_ne (show j ≠ i from fun eq => fresh (eq ▸ hj)) _ _)⟩

/-- Prescribe either boundary edge or any one interior edge. -/
theorem force_edge (h t : I) (l : List I) (a b u v : Q) (i : I)
    (nd : (h :: (l ++ [t])).Nodup)
    (allowed : (i = h ∧ v = b) ∨ i ∈ l ∨ (i = t ∧ u = a)) :
    ∃ e, wires e (h :: (l ++ [t])) a b ∧ e i = (u,v) := by
  classical
  induction l generalizing h b with
  | nil =>
    rcases allowed with ⟨rfl, rfl⟩ | bad | ⟨rfl, rfl⟩
    · have ne : i ≠ t := by simpa using nd
      exact ⟨fun j => if j = i then (u,v) else (a,u), by simp [wires, Ne.symm ne]⟩
    · contradiction
    · have ne : h ≠ i := by simpa using nd
      exact ⟨fun j => if j = i then (u,v) else (v,b), by simp [wires, ne]⟩
  | cons j l ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    rcases allowed with ⟨rfl, rfl⟩ | other
    · obtain ⟨e, he⟩ := route_exists _ rest (by simp) a u
      refine ⟨Function.update e i (u,v), ?_, Function.update_self ..⟩
      rw [wires, Function.update_self]
      exact ⟨rfl, keep_wires he (fun k hk =>
        Function.update_of_ne (show k ≠ i from fun eq => fresh (eq ▸ hk)) _ _)⟩
    · have ne : i ≠ h := by
        intro eq
        subst i
        apply fresh
        simp only [List.mem_append, List.mem_singleton]
        exact other.imp_right And.left
      obtain ⟨e, he, edge⟩ := ih j v rest (by
        rcases other with mem | last
        · rcases List.mem_cons.mp mem with eq | mem
          · exact .inl ⟨eq, rfl⟩
          · exact .inr (.inl mem)
        · exact .inr (.inr last))
      refine ⟨Function.update e h (v,b), ?_, by rw [Function.update_of_ne ne, edge]⟩
      rw [wires, Function.update_self]
      exact ⟨rfl, keep_wires he (fun k hk =>
        Function.update_of_ne (show k ≠ h from fun eq => fresh (eq ▸ hk)) _ _)⟩

theorem slots_nodup (n : ℕ) : (slots n).Nodup := by
  unfold slots
  rw [List.nodup_append]
  exact ⟨List.nodup_ofFn.mpr (Option.some_injective _), by simp, by simp [List.mem_ofFn]⟩

private abbrev Live (n : ℕ) :=
  (Fin n × Fin (n+1) × Fin (n+1)) ⊕ Fin (n+1) ⊕ Fin (n+1)

private def edge {n : ℕ} : Live n → Vars n
  | .inl (i,u,v) => (some i.succ,u,v)
  | .inr (.inl u) => (some 0,u,0)
  | .inr (.inr v) => (none,0,v)

private theorem edge_inj (n : ℕ) : Function.Injective (edge (n := n)) := by
  rintro (⟨i,u,v⟩ | u | v) (⟨j,x,y⟩ | x | y) <;> simp [edge, Ne.symm (Fin.succ_ne_zero _)]

private theorem live_path {n : ℕ} (z : Live n) :
    ∃ e, wires e (slots n) (0 : Fin (n+1)) 0 ∧
      edge z ∈ (slots n).map (pick e) := by
  let l := List.ofFn (fun j : Fin n => some j.succ)
  have shape : slots n = some 0 :: (l ++ [none]) := by
    rw [slots, List.ofFn_succ, List.cons_append]
  have nd := slots_nodup n
  rw [shape] at nd ⊢
  generalize h : edge z = w
  obtain ⟨i,u,v⟩ := w
  have ok : (i = some 0 ∧ v = 0) ∨ i ∈ l ∨ (i = none ∧ u = 0) := by
    rcases z with ⟨j,x,y⟩ | x | y <;> simp [edge] at h
    · obtain ⟨rfl, rfl, rfl⟩ := h
      exact .inr (.inl (List.mem_ofFn.mpr ⟨j,rfl⟩))
    · obtain ⟨rfl, rfl, rfl⟩ := h
      exact .inl ⟨rfl,rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ := h
      exact .inr (.inr ⟨rfl,rfl⟩)
  obtain ⟨e, good, val⟩ := force_edge (some 0) none l 0 0 u v i nd ok
  refine ⟨e, good, List.mem_map.mpr ⟨i, ?_, ?_⟩⟩
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    exact ok.imp And.left (Or.imp_right And.left)
  · rw [pick, val]

/-- Only coefficients of valid paths are needed for this bound. -/
theorem live_variables {n : ℕ} {q : MvPolynomial (Vars n) K}
    (correct : ∀ e, wires e (slots n) (0 : Fin (n+1)) 0 →
      q.coeff (Mixed.powers ((slots n).map (pick e))) ≠ 0) :
    n*((n+1)*(n+1)) + ((n+1)+(n+1)) ≤ q.vars.card := by
  classical
  have le : (univ : Finset (Live n)).card ≤ q.vars.card := by
    apply Finset.card_le_card_of_injOn edge _ (edge_inj n).injOn
    intro z _
    obtain ⟨e, ok, mem⟩ := live_path z
    exact (mem_vars_iff_mem_support _).mpr ⟨_, mem_support_iff.mpr (correct e ok),
      Finsupp.mem_support_iff.mpr (Mixed.powers_pos _ _ mem).ne'⟩
  simpa only [Live, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using le

theorem Answers.leaf_bound {n s : ℕ} (h : Answers K n s) :
    n*((n+1)*(n+1)) + ((n+1)+(n+1)) ≤ s+1 := by
  classical
  obtain ⟨q, ⟨j, tree, cost⟩, agree⟩ := h
  refine (live_variables (q := q) ?_).trans (tree.variable_bound.trans (by omega))
  intro e good
  rw [agree _ (by simp [Mixed.powers_degree, slots]), squareEntry,
    coefficient K _ (slots_nodup n) _ _ e, ite_eq_left good]
  exact one_ne_zero

end Chain
end DeltaCircuit.AlgebraicComplexity.Valiant
