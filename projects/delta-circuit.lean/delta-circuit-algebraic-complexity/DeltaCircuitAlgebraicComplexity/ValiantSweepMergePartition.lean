import DeltaCircuitAlgebraicComplexity.ValiantSweepMergeCost

/-! Minimize the number of occupied labels. The certificate is kept
for each original fiber, even when its cheapest reading changes. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Fintype J] [Field K] [Fintype Q] {d m n : ℕ}
  {f : J → Ports Q d → K} {l : J → J} {i j : J}

def occupied (l : J → J) := univ.image l
def routeFiber (l : J → J) (i : J) := univ.filter fun a => l a = i

def Routed (f : J → Ports Q d → K) (m n : ℕ) (l : J → J) :=
  ∀ i ∈ occupied l, Paid f m n (routeFiber l i)

def Exclusive (f : J → Ports Q d → K) (m n : ℕ) (l : J → J) :=
  ∀ c, Route d m c → ∀ i ∈ occupied l, ∀ j ∈ occupied l,
    ¬ Unfillable (subtotal f (routeFiber l i)) c ((routeFiber l i).card*n) →
    ¬ Unfillable (subtotal f (routeFiber l j)) c ((routeFiber l j).card*n) → i = j

theorem routeFiber_nonempty (hi : i ∈ occupied l) : (routeFiber l i).Nonempty := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩

theorem shrink_labels (x : Q) (ok : Routed f m n l) (hi : i ∈ occupied l)
    (hj : j ∈ occupied l) (ne : i ≠ j) {c : Side} (route : Route d m c)
    (left : ¬ Unfillable (subtotal f (routeFiber l i)) c ((routeFiber l i).card*n))
    (right : ¬ Unfillable (subtotal f (routeFiber l j)) c ((routeFiber l j).card*n)) :
    ∃ l' : J → J, Routed f m n l' ∧ (occupied l').card < (occupied l).card := by
  let u := fun a => if l a = j then i else l a
  have sub : occupied u ⊆ (occupied l).erase j := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    by_cases e : l a = j
    · simpa only [u,ite_eq_left e] using mem_erase.mpr ⟨ne,hi⟩
    simpa only [u,ite_eq_right e] using mem_erase.mpr ⟨e,(show l a ∈ occupied l from mem_image.mpr ⟨a,ha,rfl⟩)⟩
  refine ⟨u,?_,(card_le_card sub).trans_lt (card_erase_lt_of_mem hj)⟩
  intro b hb
  obtain ⟨bj,orig⟩ := mem_erase.mp (sub hb)
  by_cases bi : b = i
  · subst b
    have dis : Disjoint (routeFiber l i) (routeFiber l j) := by
      apply disjoint_left.mpr
      intro a hai haj
      exact ne ((mem_filter.mp hai).2.symm.trans (mem_filter.mp haj).2)
    have eq : routeFiber u i = routeFiber l i ∪ routeFiber l j := by
      ext a
      by_cases e : l a = j <;> simp [routeFiber,u,e]
    rw [eq]
    exact merge_paid x (ok i hi) (ok j hj) (routeFiber_nonempty hi) (routeFiber_nonempty hj)
      dis route left right
  have eq : routeFiber u b = routeFiber l b := by
    ext a
    by_cases e : l a = j <;> simp [routeFiber,u,e,Ne.symm bi,Ne.symm bj]
  rw [eq]
  exact ok b orig

theorem minimal_routing (x : Q) (one : ∀ i, ∃ e, Route d m e ∧ Readable e n (f i)) :
    ∃ l : J → J, Routed f m n l ∧ Exclusive f m n l := by
  have init : Routed f m n id := by
    intro i _
    obtain ⟨e,he,cost⟩ := one i
    have eq : routeFiber id i = {i} := by ext; simp [routeFiber]
    rw [eq]
    refine ⟨e,f i,he,by simpa using cost,fun z _ => by simp [subtotal],?_⟩
    simp [changed,subtotal]
  have existsSize : ∃ k : ℕ, ∃ u : J → J, Routed f m n u ∧ (occupied u).card = k :=
    ⟨_,id,init,rfl⟩
  obtain ⟨u,hu,sz⟩ := Nat.find_spec existsSize
  refine ⟨u,hu,fun c route i hi j hj left right => ?_⟩
  by_contra ne
  obtain ⟨v,hv,lt⟩ := shrink_labels x hu hi hj ne route left right
  exact (Nat.find_min' existsSize ⟨v,hv,rfl⟩).not_gt (lt.trans_eq sz)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
