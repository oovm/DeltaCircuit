import DeltaCircuitAlgebraicComplexity.ValiantSweepClasses

/-! A chain is made of actual simultaneous nonzero responses at wrong
inputs. It can survive adversarial deletions even when its endpoints do
not respond at a common address. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] {d m : ℕ} {a b : Q}
  {g : J → Ports Q d → K} {E : Finset (Ports Q d)} {c : J → Side} {r : J → ℕ}

abbrev Reach (g : J → Ports Q d → K) (E : Finset (Ports Q d)) :=
  Relation.ReflTransGen (Together g E)

theorem Together.swap {i j : J} (h : Together g E i j) : Together g E j i := by
  obtain ⟨z,bad,out,u,v⟩ := h
  exact ⟨z,bad,out,v,u⟩

variable [Fintype J]

def component (g : J → Ports Q d → K) (E : Finset (Ports Q d)) (i : J) :=
  univ.filter (Reach g E i)

theorem same_component {i j : J} (h : Together g E i j) :
    component g E i = component g E j := by
  ext k
  simp only [component,mem_filter,mem_univ,true_and]
  exact ⟨fun path => .head h.swap path, fun path => .head h path⟩

theorem reaches {i j : J} (e : component g E i = component g E j) : Reach g E i j := by
  have mem : j ∈ component g E j := mem_filter.mpr ⟨mem_univ _,.refl⟩
  rw [← e] at mem
  exact (mem_filter.mp mem).2

variable [Fintype Q]

def Linked (g : J → Ports Q d → K) (c : J → Side) (E : Finset (Ports Q d)) : Prop :=
  ∃ i j, i ≠ j ∧ Cross d (c i) (c j) ∧ Reach g E i j

theorem linked (root : ∀ i, c i 0 = true)
    (cost : ∀ j, Separated (fun x y => g j (join (c j) x y)) (r j))
    (large : ∀ j, m ≤ (boundary (c j) d).card)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (bad : ∀ z ∈ E, Off z) (hd : m ≤ d)
    (few : (∑ j, r j) + ∑ j, (touched E (g j)).card < Fintype.card Q ^ m) :
    Linked g c E := by
  by_contra no
  exact few.not_ge (partition_bound (component g E) (fun _ _ => same_component)
    (fun i j ne same cross => no ⟨i,j,ne,cross,reaches same⟩) root cost large eq bad hd)

theorem linked_card (root : ∀ i, c i 0 = true)
    (cost : ∀ j, Separated (fun x y => g j (join (c j) x y)) (r j))
    (large : ∀ j, m ≤ (boundary (c j) d).card)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (bad : ∀ z ∈ E, Off z) (hd : m ≤ d)
    (few : (∑ j, r j) + Fintype.card J * E.card < Fintype.card Q ^ m) :
    Linked g c E := by
  apply linked root cost large eq bad hd
  apply lt_of_le_of_lt _ few
  apply Nat.add_le_add_left
  have le := sum_le_card_nsmul univ (fun j => (touched E (g j)).card) E.card
    (fun j _ => card_filter_le _ _)
  simpa only [card_univ,smul_eq_mul] using le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
