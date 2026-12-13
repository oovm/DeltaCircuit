import DeltaCircuitAlgebraicComplexity.ValiantGridRowWindow

/-! Sample only the joint columns seen on an admissible product of rows.
Pointwise local masks restore zeros outside that product after decoding. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k r : ℕ} {K A B : Type} [Field K] [Fintype A] [Fintype B]
  {f : Fin k → Tensor (Arena d) (A × B) K} {x : Tensor (Arena d) A K}

omit [Fintype A] in
theorem Isolates.window (h : Isolates f x) (S : Set (Arena d → A)) [Fintype S] :
    ∃ n ≤ k * Fintype.card S, ∃ b : Fin n → (Arena d → B), Function.Injective b ∧
      ∀ j : Fin k, ∃ c : Fin n → K, ∀ i, ∀ a ∈ S,
        (∑ t, c t • columnAt (f i) (b t)) a = if i = j then x a else 0 := by
  classical
  let cols (b : Arena d → B) (i : Fin k) (a : S) := jointColumn f b i a.val
  let v (a : S) := x a.val
  have all (j : Fin k) : JointResponse.Reads K cols v j := by
    obtain ⟨c,eq⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (h j)
    apply (Submodule.mem_span_range_iff_exists_fun K).mpr
    refine ⟨c,?_⟩
    funext i a
    have part := congrFun (congrFun eq i) a.val
    simpa [Finset.sum_apply,Pi.single_apply,cols,v,ite_apply] using part
  obtain ⟨n,le,b,inj,read⟩ := JointResponse.common_readouts all
  rw [Fintype.card_fin,Module.finrank_pi] at le
  refine ⟨n,le,b,inj,?_⟩
  intro j
  obtain ⟨c,eq⟩ := read j
  refine ⟨c,?_⟩
  intro i a ha
  simpa only [Finset.sum_apply,Pi.smul_apply,cols,v,jointColumn,ite_apply,Pi.zero_apply]
    using congrFun (eq i) (⟨a,ha⟩ : S)

theorem restore_rows {g : Tensor (Arena d) A K} (P : Arena d → A → Prop)
    (support : ∀ a, x a ≠ 0 → ∀ i, P i (a i))
    (same : ∀ a, (∀ i, P i (a i)) → g a = x a) :
    Locally (box g) (box x) := by
  classical
  change Restricts g x
  refine ⟨fun i a b => if a = b ∧ P i b then 1 else 0,?_⟩
  funext b
  change (∑ a, g a * ∏ i, if a i = b i ∧ P i (b i) then (1 : K) else 0) = x b
  by_cases ok : ∀ i, P i (b i)
  · rw [Finset.sum_eq_single b]
    · simp [ok,same b ok]
    · intro a _ ne
      obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]),mul_zero]
    · simp
  · have zero : x b = 0 := by_contra fun ne => ok (support b ne)
    push Not at ok
    obtain ⟨i,hi⟩ := ok
    rw [zero]
    exact Finset.sum_eq_zero fun a _ => by
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]),mul_zero]

theorem Isolates.window_decode (h : Isolates f x) (site : Arena d)
    (fit : FitsRows (box x) r) (j : Fin k) :
    Locally (selectTree (box (f j)) (Nat.clog 2 k + r)) (box x) := by
  change ∃ P : Arena d → A → Prop, (∀ a, x a ≠ 0 → ∀ i, P i (a i)) ∧
    ∃ _ : Fintype {a : Arena d → A // ∀ i, P i (a i)},
      Fintype.card {a : Arena d → A // ∀ i, P i (a i)} ≤ 2^r at fit
  obtain ⟨P,support,fs,size⟩ := fit
  let S : Set (Arena d → A) := {a | ∀ i, P i (a i)}
  let : Fintype S := fs
  obtain ⟨n,le,b,_,reads⟩ := h.window S
  obtain ⟨c,eq⟩ := reads j
  have count : n ≤ 2^(Nat.clog 2 k + r) := by
    rw [pow_add]
    exact le.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) k) size)
  apply (readout_local site b c count (f j)).comp
  apply restore_rows P support
  intro a ha
  exact (eq j a ha).trans (ite_eq_left rfl)

theorem prefix_recovery {m n : ℕ} (hd : 0 < d)
    (g : Fin k → Tensor (Arena d)
      ((copies (fullBlock d K) m).alphabet × (copies (fullBlock d K) n).alphabet) K)
    (iso : Isolates g (copies (fullBlock d K) m).data) (j : Fin k) :
    let z := copies (fullBlock d K) m
    let := z.finite
    let := (copies (fullBlock d K) n).finite
    Locally (selectTree (box (g j)) (Nat.clog 2 k + 2*d*m)) z := by
  let := (copies (fullBlock d K) m).finite
  let := (copies (fullBlock d K) n).finite
  exact iso.window_decode (.inr (⟨0,hd⟩,true)) (power_rows K d m) j

theorem TestedPair.recovery {m n : ℕ} {p L : ℝ}
    (h : TestedPair (copies (fullBlock d K) m) (copies (fullBlock d K) n) k p L)
    (hd : 0 < d) :
    let z := copies (fullBlock d K) m
    let w := copies (fullBlock d K) n
    let := z.finite
    let := w.finite
    ∃ g : Fin k → Tensor (Arena d) (z.alphabet × w.alphabet) K,
      (∑ i, g i) = tensor z.data w.data ∧ (∀ i, Within 1 p (g i)) ∧
      Isolates g z.data ∧
      ∀ i, Locally (selectTree (box (g i)) (Nat.clog 2 k + 2*d*m)) z := by
  let := (copies (fullBlock d K) m).finite
  let := (copies (fullBlock d K) n).finite
  obtain ⟨f,sum,cap,_,_,iso⟩ := h
  exact ⟨f,sum,cap,iso,prefix_recovery (m := m) (n := n) hd f iso⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
