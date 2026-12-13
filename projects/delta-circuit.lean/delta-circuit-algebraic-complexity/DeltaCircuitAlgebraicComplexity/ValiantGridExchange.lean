import DeltaCircuitAlgebraicComplexity.ValiantGridParityPrice

/-! Exchange terminal heights without moving the slots. A demand is
invariant, a broadcast is invisible, and a link reads just one switch. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal
variable {d : ℕ} {K : Type} [Field K] {c p : ℝ} {y : Format (Arena d) K}

def exchange (h : Arena d → ℝ) (s : Finset (Fin d)) : Arena d → ℝ
  | .inl a => h (.inl a)
  | .inr (e,b) => h (tipAt e (if e ∈ s then !b else b))

theorem exchange_empty (h : Arena d → ℝ) : exchange h ∅ = h := by
  funext i
  rcases i with a | ⟨e,b⟩ <;> simp [exchange,tipAt]

def splitsSites (g : Grid d) (S : Site d → Prop) (h : Arena d → ℝ) (t : ℝ) :=
  (∃ i, S i ∧ h (place g (.inl i)) < t) ∧ (∃ j, S j ∧ ¬h (place g (.inl j)) < t)

theorem signal_level (K : Type) [Field K] (g : Grid d) {S : Site d → Prop} (mem : ∃ i, S i)
    (h : Arena d → ℝ) (t : ℝ) :
    levelRank h t (signal K g S) = by
      classical
      exact if splitsSites g S h t then 2 else 1 := by
  classical
  let E := Equiv.sumCompl (fun i => h i < t)
  have atSlot (i : Site d) : Idle.image (place g) S (place g (.inl i)) ↔ S i := by
    simp [Idle.image]
  have unpack (a : Arena d) (k : Idle.image (place g) S a) :
      ∃ i, S i ∧ place g (.inl i) = a := by
    obtain ⟨i | i,rfl⟩ := (place g).surjective a
    · exact ⟨i,(atSlot i).mp k,rfl⟩
    · simp [Idle.image] at k
  have eq : Cut.crosses E (Idle.image (place g) S) ↔ splitsSites g S h t := by
    constructor
    · rintro ⟨⟨l,hl⟩,⟨r,hr⟩⟩
      obtain ⟨i,si,ei⟩ := unpack l.val hl
      obtain ⟨j,sj,ej⟩ := unpack r.val hr
      exact ⟨⟨i,si,ei.symm ▸ l.property⟩,⟨j,sj,ej.symm ▸ r.property⟩⟩
    · rintro ⟨⟨i,si,hi⟩,⟨j,sj,hj⟩⟩
      exact ⟨⟨⟨_,hi⟩,(atSlot i).mpr si⟩,⟨⟨_,hj⟩,(atSlot j).mpr sj⟩⟩
  obtain ⟨i,hi⟩ := mem
  change Cut.value E (array K (share false (Idle.image (place g) S))) = _
  rw [Cut.share_rank E K false ⟨_,(atSlot i).mpr hi⟩,Fintype.card_bool]
  simp only [eq]

theorem signal_level_congr (K : Type) [Field K] (g : Grid d) {S : Site d → Prop}
    (mem : ∃ i, S i) {h h' : Arena d → ℝ} (t : ℝ)
    (agree : ∀ i, S i → h (place g (.inl i)) = h' (place g (.inl i))) :
    levelRank h t (signal K g S) = levelRank h' t (signal K g S) := by
  classical
  have eq : splitsSites g S h t ↔ splitsSites g S h' t := by
    unfold splitsSites
    exact and_congr (exists_congr fun i => and_congr_right fun hi => by rw [agree i hi])
      (exists_congr fun i => and_congr_right fun hi => by rw [agree i hi])
  rw [signal_level K g mem,signal_level K g mem]
  simp only [eq]

theorem demand_exchange (K : Type) [Field K] (h : Arena d → ℝ) (t : ℝ)
    (s : Finset (Fin d)) (e : Fin d) :
    levelRank (exchange h s) t (demand K e) = levelRank h t (demand K e) := by
  classical
  let S := fun i : Site d => i = .inr (e,false) ∨ i = .inr (e,true)
  have mem : ∃ i, S i := ⟨_,Or.inl rfl⟩
  have eq : splitsSites 0 S (exchange h s) t ↔ splitsSites 0 S h t := by
    simp only [splitsSites,S,or_and_right,exists_or,exists_eq_left]
    by_cases a : e ∈ s <;> simp [place,exchange,tipAt,a,or_comm]
  unfold demand
  rw [signal_level K 0 mem,signal_level K 0 mem]
  simp only [eq]

theorem levelRank_pair_eq (h : Arena d → ℝ) (t : ℝ) (x z : Format (Arena d) K) :
    levelRank h t (x.pair z) = levelRank h t x * levelRank h t z := by
  let := x.finite
  let := z.finite
  exact Cut.product (Equiv.sumCompl fun i => h i < t) x.data z.data

theorem Targets.exchange_eq (a : Targets d K c y p) (h : Arena d → ℝ) (t : ℝ)
    (s : Finset (Fin d)) : levelRank (exchange h s) t y = levelRank h t y := by
  induction a with
  | empty => exact (Cut.unit_value _ K).trans (Cut.unit_value _ K).symm
  | single e => exact demand_exchange K h t s e
  | pair _ _ i j => rw [levelRank_pair_eq,levelRank_pair_eq,i,j]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
