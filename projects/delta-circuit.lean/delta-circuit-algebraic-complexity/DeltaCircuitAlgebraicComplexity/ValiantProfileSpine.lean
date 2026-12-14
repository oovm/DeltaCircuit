import DeltaCircuitAlgebraicComplexity.ValiantCrossBits

/-! Follow any path to a leaf in a split profile. Each sibling on this
path gives a separate block, and the leaf gives the last block. Only
addresses encountered on this path must be opened. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Mixed.Profile

variable {I σ K : Type} [Field K]

inductive Spine : Profile I → List (List I) → ℕ → Prop where
  | tip (i : I) : Spine (.tip i) [[i]] 0
  | left {s u l b} (j : ℕ) : Spine s l b →
      Spine (.node j s u) (u.slots :: l) (j+b)
  | right {s u l b} (j : ℕ) : Spine u l b →
      Spine (.node j s u) (s.slots :: l) (j+b)

variable {s : Profile I} {l : List (List I)} {b : ℕ}

theorem slots_nonempty (s : Profile I) : s.slots ≠ [] := by
  induction s with
  | tip => simp [slots]
  | node _ _ _ h _ => simp [slots,h]

theorem Spine.order (r : Spine s l b) : l.flatten.Perm s.slots := by
  induction r with
  | tip => simp [slots]
  | left j _ ih =>
    rw [List.flatten_cons,slots]
    exact List.perm_append_comm.trans (ih.append_right _)
  | right j _ ih =>
    rw [List.flatten_cons,slots]
    exact ih.append_left _

theorem Spine.nonempty (r : Spine s l b) : ∀ a ∈ l, a ≠ [] := by
  induction r with
  | tip => simp
  | left _ _ ih | right _ _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact slots_nonempty _
    · exact ih a h

theorem Spine.price (r : Spine s l b) : b + l.length ≤ s.longest + 1 := by
  induction r with
  | tip => simp [longest]
  | left _ _ ih | right _ _ ih =>
    simp only [List.length_cons,longest]
    omega

theorem long_spine (s : Profile I) :
    ∃ l b, Spine s l b ∧ 2*s.leaves ≤ 2^l.length := by
  induction s with
  | tip i => exact ⟨_,_,.tip i,by simp [leaves]⟩
  | node j s u ih jh =>
    by_cases ge : u.leaves ≤ s.leaves
    · obtain ⟨l,b,r,h⟩ := ih
      refine ⟨_,_,.left (u := u) j r,?_⟩
      rw [List.length_cons,pow_succ,leaves]
      omega
    · obtain ⟨l,b,r,h⟩ := jh
      refine ⟨_,_,.right (s := s) j r,?_⟩
      rw [List.length_cons,pow_succ,leaves]
      omega

def Uses (a : List I) (f : (I → σ) → K) : Prop :=
  ∀ x y, (∀ i ∈ a, x i = y i) → f x = f y

/-- A product with one local function per block, on all inputs together. -/
inductive Factored : List (List I) → ((I → σ) → K) → Prop where
  | singleton {a f} : Uses a f → Factored [a] f
  | cons {l a f g} : Uses a f → Factored l g → Factored (a::l) (fun x => f x * g x)

def Products (l : List (List I)) (b : ℕ) (f : (I → σ) → K) : Prop :=
  ∃ g : Fin (2^b) → (I → σ) → K, (∀ i, Factored l (g i)) ∧ ∀ x, f x = ∑ i, g i x

private theorem cons_products {a : List I} {j : ℕ}
    {f g : Fin (2^j) → (I → σ) → K} (h : ∀ i, Uses a (f i))
    (p : ∀ i, Products l b (g i)) :
    Products (a::l) (j+b) (fun x => ∑ i, f i x * g i x) := by
  choose terms good eq using p
  let e : (Fin (2^j) × Fin (2^b)) ≃ Fin (2^(j+b)) :=
    Fintype.equivFinOfCardEq (by simp [pow_add])
  refine ⟨fun z x => f (e.symm z).1 x * terms (e.symm z).1 (e.symm z).2 x,
    fun z => .cons (h _) (good _ _),fun x => ?_⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply,eq,Finset.mul_sum]

theorem Spine.products (r : Spine s l b) (f : Decoder σ K s) :
    Products l b (fun x => contract x s f) := by
  induction r with
  | tip i =>
    refine ⟨fun _ x => f (x i),fun _ => .singleton ?_,fun x => ?_⟩
    · exact fun x y h => congrArg f (h i (by simp))
    · simp [contract]
  | @left s u l b j _ ih =>
    simp only [contract,mul_comm (contract _ s _) (contract _ u _)]
    exact cons_products (f := fun z x => contract x u (f z).2)
      (g := fun z x => contract x s (f z).1)
      (fun z => contract_congr u (f z).2) (fun z => ih (f z).1)
  | @right s u l b j _ ih =>
    simp only [contract]
    exact cons_products (f := fun z x => contract x s (f z).1)
      (g := fun z x => contract x u (f z).2)
      (fun z => contract_congr s (f z).1) (fun z => ih (f z).2)

end DeltaCircuit.AlgebraicComplexity.Valiant.Mixed.Profile
