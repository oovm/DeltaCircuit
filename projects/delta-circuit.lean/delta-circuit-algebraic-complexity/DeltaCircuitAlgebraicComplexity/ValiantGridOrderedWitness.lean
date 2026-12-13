import DeltaCircuitAlgebraicComplexity.ValiantGridFreeElimination

/-! A fixed order of deletions admits one original occurrence passing every
stage, including all cuts exposing the remaining block in a fixed orientation. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d N k : ℕ} {K A I : Type} [Field K] [Fintype A] [Nonempty A] [Fintype I]
  {z : I → Format (Arena d) K} {s : Finset (Fin d)} {t : Finset I} {c B : ℝ}

def passesOrder (q k : ℕ) (w : Format (Arena d) K) :
    Finset (Fin d) → List (Fin d) → Prop
  | _, [] => True
  | s, i :: l => strongTip s i q k w ∧ passesOrder q k w (s.erase i) l

theorem WordSum.best (src : WordSum A z s t) (σ : Fin d → Bool) :
    ∃ a ∈ t, ∀ h u, exposes s σ h u →
      (Fintype.card A)^s.card ≤ Fintype.card I * levelRank h u (z a) := by
  classical
  by_contra! bad
  choose! h u ok small using bad
  exact (src.ranks σ h u ok).not_gt
    (small_total _ _ (pow_pos Fintype.card_pos _) small)

theorem WordSum.ordered (src : WordSum A z s t) (l : List (Fin d)) (nd : l.Nodup)
    (sub : ∀ i ∈ l, i ∈ s) (σ : Fin d → Bool) :
    ∃ a ∈ t, passesOrder (Fintype.card A) (Fintype.card I) (z a) s l ∧
      ∀ h u, exposes (s \ l.toFinset) σ h u →
        (Fintype.card A)^(s \ l.toFinset).card ≤ Fintype.card I * levelRank h u (z a) := by
  classical
  induction l generalizing s t with
  | nil =>
    obtain ⟨a,mem,ok⟩ := src.best σ
    exact ⟨a,mem,trivial,by simpa using ok⟩
  | cons i l ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨v,vt,rest,strong⟩ := src.retain (sub i List.mem_cons_self)
    have live (j) (mem : j ∈ l) : j ∈ s.erase i :=
      Finset.mem_erase.mpr ⟨fun eq => out (eq ▸ mem),sub j (List.mem_cons_of_mem _ mem)⟩
    obtain ⟨a,av,pass,ok⟩ := ih rest tail live
    have eq : s \ (i :: l).toFinset = s.erase i \ l.toFinset := by
      ext j
      simp only [Finset.mem_sdiff,List.toFinset_cons,Finset.mem_insert,Finset.mem_erase]
      tauto
    refine ⟨a,vt av,⟨strong a av,pass⟩,?_⟩
    rw [eq]
    exact ok

theorem FromFamily.ordered (src : FromFamily (copies (fullBlock d K) N) z)
    (l : List (Fin d)) (nd : l.Nodup) (σ : Fin d → Bool) :
    ∃ a, passesOrder (2^N) (Fintype.card I) (z a) Finset.univ l ∧
      ∀ h u, exposes l.toFinsetᶜ σ h u →
        2^(N*l.toFinsetᶜ.card) ≤ Fintype.card I * levelRank h u (z a) := by
  obtain ⟨Q,fq,card,src'⟩ := src.words
  have p : 0 < Fintype.card Q := by rw [card]; positivity
  let := Fintype.card_pos_iff.mp p
  obtain ⟨a,_,pass,ok⟩ := src'.ordered l nd (fun _ _ => Finset.mem_univ _) σ
  rw [card] at pass ok
  exact ⟨a,pass,by simpa only [Finset.compl_eq_univ_sdiff,pow_mul] using ok⟩

theorem ordered_sources (src : UnderCap c (copies (fullBlock d K) N) B k) :
    ∃ z : Fin k → Format (Arena d) K, FromFamily (copies (fullBlock d K) N) z ∧
      (∀ a, ∃ p, Stock d K c (z a) p ∧ p ≤ B) ∧
      ∀ (l : List (Fin d)), l.Nodup → ∀ σ : Fin d → Bool,
        ∃ a, passesOrder (2^N) k (z a) Finset.univ l ∧
          ∀ h u, exposes l.toFinsetᶜ σ h u → 2^(N*l.toFinsetᶜ.card) ≤ k * levelRank h u (z a) := by
  obtain ⟨z,f,buy⟩ := indexed_sources src
  exact ⟨z,f,buy,fun l nd σ => by simpa only [Fintype.card_fin] using f.ordered l nd σ⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
