import DeltaCircuitAlgebraicComplexity.ValiantSeedPrice

/-! Local geometry is tested one bit at a time, but in all tensor
backgrounds. No multiplicativity appears on the seed side. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions

variable {d : ℕ} {K : Type} [Field K] {c : ℝ}

def signal (K : Type) [Field K] (g : Grid d) (s : Site d → Prop) : Format (Arena d) K :=
  box (array K (share false (Idle.image (place g) s)))

theorem signal_ne (K : Type) [Field K] (g : Grid d) {s : Site d → Prop} (h : ∃ i, s i) :
    array K (share false (Idle.image (place g) s)) ≠ 0 := by
  obtain ⟨i,hi⟩ := h
  apply Cut.share_ne
  refine ⟨place g (.inl i), ?_⟩
  simpa only [Idle.image, Equiv.symm_apply_apply, Sum.elim_inl] using hi

theorem member_exists (s : Profile ℕ) (fits : ∀ i ∈ s.slots, i ≤ d) :
    ∃ i, members d s i := by
  obtain ⟨i, hi⟩ := slot_nonempty s
  have mem := List.mem_toFinset.mp hi
  exact ⟨.inl ⟨i, Nat.lt_succ_of_le (fits i mem)⟩, mem⟩

structure SeedTests (S : Seed (Arena d) K) (c : ℝ) : Prop where
  edge : ∀ (e : Fin d) z, Real.exp (2 / c) * S.val z ≤
    S.raw z (signal K (0 : Grid d) (fun i : Site d => i = .inr (e,false) ∨ i = .inr (e,true)))
  diagonal : ∀ (g : Grid d) (s : Profile ℕ), (∀ i ∈ s.slots, i ≤ d) → ∀ z,
    S.raw z (signal K g (members d s)) ≤ Real.exp (stepSize d * width d (read g) s / c) * S.val z
  link : ∀ (g : Grid d) (p : Port d) z,
    S.raw z (signal K g (fun i : Site d => i = .inl (endpoint p) ∨ i = .inr p)) ≤
      Real.exp (lengthAt d (read g) (stepSize d) p / c) * S.val z

theorem SeedTests.prices {S : Seed (Arena d) K} (t : SeedTests S c)
    (hc : 0 < c) {F : Gauge (Arena d) K} (hf : F.val ∈ S.states) :
    Tests (F.cost c hc.le) where
  edge e := by
    apply (F.le_cost_iff hc (signal_ne K (0 : Grid d)
      (s := fun i : Site d => i = .inr (e,false) ∨ i = .inr (e,true))
      ⟨.inr (e,false), Or.inl rfl⟩)).mpr
    exact Seed.transfer_lower hf _ (t.edge e)
  diagonal g s fits := by
    apply (F.cost_le_iff hc (signal_ne K g (member_exists s fits))).mpr
    exact Seed.transfer_upper hf _ (t.diagonal g s fits)
  link g p := by
    apply (F.cost_le_iff hc (signal_ne K g
      (s := fun i : Site d => i = .inl (endpoint p) ∨ i = .inr p)
      ⟨.inr p, Or.inr rfl⟩)).mpr
    exact Seed.transfer_upper hf _ (t.link g p)

theorem Tests.contexts {F : Gauge (Arena d) K} (hc : 0 < c)
    (t : Tests (F.cost c hc.le)) : SeedTests F.seed c where
  edge e := by
    apply F.context_lower
    exact (F.le_cost_iff hc (signal_ne K (0 : Grid d)
      (s := fun i : Site d => i = .inr (e,false) ∨ i = .inr (e,true))
      ⟨.inr (e,false), Or.inl rfl⟩)).mp (t.edge e)
  diagonal g s fits := by
    apply F.context_upper
    exact (F.cost_le_iff hc (signal_ne K g (member_exists s fits))).mp (t.diagonal g s fits)
  link g p := by
    apply F.context_upper
    exact (F.cost_le_iff hc (signal_ne K g
      (s := fun i : Site d => i = .inl (endpoint p) ∨ i = .inr p)
      ⟨.inr p, Or.inr rfl⟩)).mp (t.link g p)

theorem seed_iff_gauge (hc : 0 < c) :
    (∃ S : Seed (Arena d) K, SeedTests S c) ↔
      ∃ F : Gauge (Arena d) K, Tests (F.cost c hc.le) := by
  constructor
  · rintro ⟨S,t⟩
    obtain ⟨F,hF⟩ := S.extract_gauge
    exact ⟨F,t.prices hc hF⟩
  · rintro ⟨F,t⟩
    exact ⟨F.seed,t.contexts hc⟩

theorem separation_of_seed (h : ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧
    ∃ c : ℝ, 0 < c ∧ ∃ S : Seed (Arena d) K, SeedTests S c) : VF K ⊂ VBP K := by
  apply separation_of_gauge
  intro N
  obtain ⟨d,hd,c,hc,t⟩ := h N
  obtain ⟨F,hF⟩ := (seed_iff_gauge hc).mp t
  exact ⟨d,hd,F,c,hc.le,hF⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
