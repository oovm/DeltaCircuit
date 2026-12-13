import DeltaCircuitAlgebraicComplexity.ValiantGridTemplateEscape

/-! Select distinct actual labels in reverse order. Each selected output
escapes the joint repair space plus all one-site changes of the later labels. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open JointResponse
variable {d k r : ℕ} {K A J T : Type} [Field K] [Fintype A] [Fintype J] [Fintype T]
  {p : ℝ} {f : Fin k → Tensor (Arena d) A K} {l : Fin k → List (Kind d K)}
  {i j : Fin k} {u : List (Kind d K)}
  {W : Fin k → Submodule K (Tensor (Arena d) A K)}

def Fresh {z : Format (Arena d) K} (S : Submodule K (Tensor (Arena d) A K))
    (L : J → Matrices z A) : (m : ℕ) → (Fin m → J) → Prop
  | 0, _ => True
  | m+1, b =>
    decode z (L (b 0)) ∉ JointResponse.pool S (directions z (L ∘ Fin.tail b)) ∧
    Fresh S L m (Fin.tail b)

omit [Fintype A] [Fintype J] in
theorem Fresh.injective {z : Format (Arena d) K} {S : Submodule K (Tensor (Arena d) A K)}
    {L : J → Matrices z A} {m : ℕ} {b : Fin m → J} (h : Fresh S L m b) :
    Function.Injective b := by
  induction m with
  | zero => exact Function.injective_of_subsingleton _
  | succ m ih =>
    obtain ⟨out,rest⟩ := h
    have miss (t : Fin m) : b 0 ≠ b t.succ := by
      intro e
      apply out
      have near : Nearby ((L ∘ Fin.tail b) t) (L (b 0)) := by
        rw [e]
        exact ⟨.inl (0,0),fun _ _ => rfl⟩
      exact near.absorbed S (L ∘ Fin.tail b)
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun c => ?_) j
    · exact fun _ => rfl
    · exact fun e => (miss c e).elim
    · exact fun e => (miss a e.symm).elim
    · exact fun e => congrArg Fin.succ (ih rest e)

theorem RankBarrier.fresh (hard : RankBarrier f l p r)
    (free : ∀ a, FreeSpace (assemble (l a)) (W a)) (base : ∀ a, f a ∈ W a)
    (ne : i ≠ j) (hu : mass u ≤ p)
    (L : J → Matrices (assemble (u ++ l i)) A)
    (diff : f j - ∑ b, decode (assemble (u ++ l i)) (L b) ∈ repairSpace W (Finset.univ.erase j))
    (m : ℕ) (room : ∀ t < m, t * Fintype.card (Arena d) < 2^r) :
    ∃ b : Fin m → J, Fresh (repairSpace W (Finset.univ.erase j)) L m b := by
  induction m with
  | zero => exact ⟨Fin.elim0,trivial⟩
  | succ m ih =>
    obtain ⟨b,h⟩ := ih fun t ht => room t (Nat.lt_succ_of_lt ht)
    obtain ⟨a,ha⟩ := hard.escape free base ne hu L diff (L ∘ b)
      (by rw [Fintype.card_fin]; exact room m (Nat.lt_succ_self _))
    refine ⟨Fin.cons a b,?_⟩
    rw [Fresh,Fin.cons_zero,Fin.tail_cons]
    exact ⟨ha,h⟩

theorem missing_decoders (t w : List (Kind d K)) {x : Tensor (Arena d) A K}
    (loc : Locally (assemble w) (box x)) :
    ∃ L : Fin (2^(missingList t w).length) → Matrices (assemble t) A,
      (∑ b, decode (assemble t) (L b)) = x := by
  let z := assemble t
  let := z.finite
  obtain ⟨v,sum,maps⟩ := expand_against t w loc
  have all (b) : ∃ L : Matrices z A, decode z L = v b := maps b
  choose L h using all
  exact ⟨L,(Finset.sum_congr rfl fun b _ => h b).trans sum⟩

theorem RankBarrier.fresh_missing (hard : RankBarrier f l p r)
    (free : ∀ a, FreeSpace (assemble (l a)) (W a)) (base : ∀ a, f a ∈ W a)
    (ne : i ≠ j) (hu : mass u ≤ p)
    (m : ℕ) (room : ∀ t < m, t * Fintype.card (Arena d) < 2^r) :
    let t := u ++ l i
    ∃ L : Fin (2^(missingList t (l j)).length) → Matrices (assemble t) A,
      (∑ b, decode (assemble t) (L b)) = f j ∧ ∃ b : Fin m → Fin (2^(missingList t (l j)).length),
        Function.Injective b ∧ Fresh (repairSpace W (Finset.univ.erase j)) L m b := by
  obtain ⟨L,sum⟩ := missing_decoders (u ++ l i) (l j) (free j _ (base j))
  obtain ⟨b,h⟩ := hard.fresh free base ne hu L
    (by rw [sum,sub_self]; exact Submodule.zero_mem _) m room
  exact ⟨L,sum,b,h.injective,h⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
