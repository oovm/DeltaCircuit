import DeltaCircuitAlgebraicComplexity.ValiantClusterRestriction

/-! The origin buckets cover many clusters globally and have bounded
diversity inside every descendant. -/

namespace DeltaCircuit.AlgebraicComplexity.Valiant.Mixed.Profile

variable {I : Type} [DecidableEq I] {s t : Profile I}

def colors (t : Profile I) (c : I → ℕ) := t.slots.toFinset.image c

omit [DecidableEq I] in
theorem length_slots (s : Profile I) : s.slots.length = s.leaves := by
  induction s with
  | tip => rfl
  | node j l r il ir => simp [slots, leaves, il, ir]

theorem many_colors (s : Profile I) (nd : s.slots.Nodup) {k : ℕ} (hk : 0 < k)
    (base : ℕ) : s.leaves ≤ (s.colors (s.bucket k base)).card * (2*k) := by
  let c := s.bucket k base
  let p := s.position base
  let code (i : I) := (c i, p i - c i*k)
  rw [← length_slots, ← List.toFinset_card_of_nodup nd, ← Finset.card_range (2*k),
    ← Finset.card_product]
  apply Finset.card_le_card_of_injOn code
  · intro i hi
    have mem := List.mem_toFinset.mp hi
    have span := s.bucket_span hk base mem
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem c hi,
      Finset.mem_range.mpr (by dsimp [code, c, p]; omega)⟩
  · intro i hi j hj eq
    have li := List.mem_toFinset.mp hi
    have lj := List.mem_toFinset.mp hj
    have a := s.bucket_span hk base li
    have b := s.bucket_span hk base lj
    have h := Prod.mk.inj eq
    dsimp [c, p] at h
    apply s.position_inj base li lj
    rw [h.1] at a
    have e := h.2
    rw [h.1] at e
    omega

theorem Below.few_colors (h : Below t s) (nd : s.slots.Nodup) {k : ℕ}
    (hk : 0 < k) (base : ℕ) :
    (t.colors (s.bucket k base)).card ≤ t.leaves/k + 2 := by
  rcases h.restrict nd k base with ⟨v,hv⟩ | ⟨p,hp⟩
  · have sub : t.colors (s.bucket k base) ⊆ {v} := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_singleton.mpr (hv i (List.mem_toFinset.mp hi))
    exact (Finset.card_le_card sub).trans (by simp)
  · have sub : t.colors (s.bucket k base) ⊆
        Finset.Ico (p/k) (p/k + (t.leaves/k + 2)) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have mem := List.mem_toFinset.mp hi
      obtain ⟨q, lo, up, _, eq⟩ := t.bucket_origin hk p mem
      rw [hp i mem, eq]
      refine Finset.mem_Ico.mpr ⟨Nat.div_le_div_right lo, (Nat.div_lt_iff_lt_mul hk).mpr ?_⟩
      have pos := (t.position_range p mem).2
      have dp := Nat.div_add_mod p k
      have dl := Nat.div_add_mod t.leaves k
      have mp := Nat.mod_lt p hk
      have ml := Nat.mod_lt t.leaves hk
      rw [Nat.mul_comm, Nat.mul_add, Nat.mul_add k (t.leaves/k), Nat.mul_two]
      omega
    exact (Finset.card_le_card sub).trans (by rw [Nat.card_Ico, Nat.add_sub_cancel_left])

end DeltaCircuit.AlgebraicComplexity.Valiant.Mixed.Profile
