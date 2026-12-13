import DeltaCircuit.BudgetWitness

/-! A directed perturbation compares two resources under the same continuation.
The truncated prices handle impossible continuations without infinity arithmetic. -/

namespace DeltaCircuit.ContextCost
variable {X Y T U : Type*} {p : T → X → ℕ → Prop} {q : U → Y → ℕ → Prop}
  {x y z : X} {a b : ℕ}

/-- Every budgeted test on the old resource is still attainable after replacement. -/
def Replaces (p : T → X → ℕ → Prop) (x y : X) (extra : ℕ) : Prop :=
  ∀ t n, p t x n → p t y (n + extra)

theorem Replaces.refl (p : T → X → ℕ → Prop) (x : X) : Replaces p x x 0 :=
  fun _ _ h => h

theorem Replaces.chain (h : Replaces p x y a) (g : Replaces p y z b) :
    Replaces p x z (a+b) := by
  intro t n test
  rw [← Nat.add_assoc]
  exact g t _ (h t n test)

/-- A postprocessor is free for this comparison if its tests pull back exactly. -/
theorem Replaces.process (h : Replaces p x y a) (f : X → Y)
    (pull : ∀ u, ∃ t, ∀ w n, q u (f w) n ↔ p t w n) :
    Replaces q (f x) (f y) a := by
  intro u n test
  obtain ⟨t,eq⟩ := pull u
  exact (eq _ _).mpr (h t _ ((eq _ _).mp test))

private theorem candidate (p : T → X → ℕ → Prop) (t : T) (x : X) (cap : ℕ) :
    ∃ n, p t x n ∨ n = cap := ⟨cap,Or.inr rfl⟩

open Classical in
noncomputable def price (p : T → X → ℕ → Prop) (t : T) (x : X) (cap : ℕ) : ℕ :=
  Nat.find (candidate p t x cap)

theorem price_spec (p : T → X → ℕ → Prop) (t : T) (x : X) (cap : ℕ) :
    p t x (price p t x cap) ∨ price p t x cap = cap := by
  classical
  exact Nat.find_spec (candidate p t x cap)

theorem price_le {t : T} {cap n : ℕ} (h : p t x n ∨ n = cap) :
    price p t x cap ≤ n := by
  classical
  exact Nat.find_min' (candidate p t x cap) h

theorem Replaces.price_bound (h : Replaces p x y a) (t : T) (cap : ℕ) :
    price p t y cap ≤ price p t x cap + a := by
  rcases price_spec p t x cap with test | eq
  · exact price_le (.inl (h t _ test))
  · rw [eq]
    exact (price_le (.inr rfl)).trans (Nat.le_add_right _ _)

theorem replaces_iff_prices (up : ∀ t w n m, n ≤ m → p t w n → p t w m) :
    Replaces p x y a ↔ ∀ t cap, price p t y cap ≤ price p t x cap + a := by
  refine ⟨Replaces.price_bound,?_⟩
  intro all t n test
  let cap := n+a+1
  have bound := (all t cap).trans (Nat.add_le_add_right (price_le (.inl test)) a)
  rcases price_spec p t y cap with ok | eq
  · exact up _ _ _ _ bound ok
  · unfold cap at eq bound
    omega

open Budget
variable {edge : X → ℕ → X → Prop}

theorem join_runs (r : Run edge x y a) (s : Run edge y z b) : Run edge x z (a+b) := by
  induction s with
  | initial => exact r
  | extend _ e ih => rw [← Nat.add_assoc]; exact ih.extend e

def finish (edge : X → ℕ → X → Prop) (goal : X → Prop) (x : X) (n : ℕ) :=
  Achievable edge x goal n

theorem finish_iff_reach :
    Replaces (finish edge) x y a ↔ ∃ n ≤ a, Run edge y x n := by
  constructor
  · intro h
    obtain ⟨z,n,r,done,le⟩ := h (fun z => z = x) 0 ⟨x,0,.initial,rfl,le_rfl⟩
    exact ⟨n,by simpa using le,done ▸ r⟩
  · rintro ⟨n,hn,r⟩ goal m ⟨z,k,s,done,le⟩
    exact ⟨z,n+k,join_runs r s,done,by omega⟩

theorem reach_iff_prices :
    (∃ n ≤ a, Run edge y x n) ↔
      ∀ t cap, price (finish edge) t y cap ≤ price (finish edge) t x cap + a := by
  rw [← finish_iff_reach]
  apply replaces_iff_prices
  rintro t w n m le ⟨z,r,path,done,cheap⟩
  exact ⟨z,r,path,done,cheap.trans le⟩

end DeltaCircuit.ContextCost
