import DeltaCircuitAlgebraicComplexity.ValiantGridEndpointLetters

/-! A switch on a binary live alphabet leaves at most one first letter
after selection. Project the selected product letters onto the tail. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k n : ℕ} {K A : Type} [Field K] [Fintype A] {e : Fin d}
  {z w : Format (Arena d) K} {s : Arena d}

theorem unique_live_letter (read : z.alphabet → Bool)
    (flip : Arena d → z.alphabet → z.alphabet)
    (fix : evaluateAt flip z.data = z.data)
    (toggle : ∀ a, read (flip s a) = !(read a))
    (small : (letters z s).card ≤ 2)
    {a b : z.alphabet} (ha : a ∈ letters z s) (hb : b ∈ letters z s)
    (eq : read a = read b) : a = b := by
  classical
  have hc : flip s a ∈ letters z s := by
    obtain ⟨y,hy,rfl⟩ := mem_letters.mp ha
    exact mem_letters.mpr ⟨fun i => flip i (y i),by
      change evaluateAt flip z.data y ≠ 0
      rw [fix]
      exact hy,rfl⟩
  have diff : read (flip s a) ≠ read a := by rw [toggle]; cases read a <;> decide
  have one : ((letters z s).erase (flip s a)).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hc]
    omega
  exact Finset.card_le_one.mp one a
    (Finset.mem_erase.mpr ⟨fun h => diff (congrArg read h.symm),ha⟩) b
    (Finset.mem_erase.mpr ⟨fun h => diff ((congrArg read h.symm).trans eq.symm),hb⟩)

theorem fixed_pair_letters (z w : Format (Arena d) K) (s : Arena d)
    (read : z.alphabet → Bool) (b : Bool)
    (inj : ∀ a ∈ letters z s, ∀ a' ∈ letters z s, read a = read a' → a = a') :
    ((letters (z.pair w) s).filter fun a => read a.1 = b).card ≤ (letters w s).card := by
  classical
  have both (a : (z.pair w).alphabet) (h : a ∈ letters (z.pair w) s) :
      a.1 ∈ letters z s ∧ a.2 ∈ letters w s := by
    obtain ⟨y,hy,rfl⟩ := mem_letters.mp h
    change z.data (fun i => (y i).1) * w.data (fun i => (y i).2) ≠ 0 at hy
    exact ⟨mem_letters.mpr ⟨_,left_ne_zero_of_mul hy,rfl⟩,
      mem_letters.mpr ⟨_,right_ne_zero_of_mul hy,rfl⟩⟩
  apply Finset.card_le_card_of_injOn (fun a : (z.pair w).alphabet => a.2)
  · intro a ha
    exact (both a (Finset.mem_filter.mp ha).1).2
  · intro a ha a' ha' eq
    obtain ⟨ma,ra⟩ := Finset.mem_filter.mp ha
    obtain ⟨ma',ra'⟩ := Finset.mem_filter.mp ha'
    exact Prod.ext (inj _ (both a ma).1 _ (both a' ma').1 (ra.trans ra'.symm)) eq

theorem fixed_power_letters (K : Type) [Field K] (e : Fin d) (n : ℕ) :
    let x := copies (fullBlock d K) (n+1)
    ∃ (read : x.alphabet → Bool) (F : Arena d → x.alphabet → x.alphabet),
      (∀ y, x.data y ≠ 0 → read (y (tipAt e true)) = read (y (tipAt e false))) ∧
      (∀ b a, read (F (tipAt e b) a) = !(read a)) ∧ evaluateAt F x.data = x.data ∧
      ∀ s b, ((letters x (tipAt e s)).filter fun a => read a = b).card ≤ 2^n := by
  let z := fullBlock d K
  let w := copies z n
  obtain ⟨read,F,sync,toggle,_,fix⟩ := block_switch K (List.finRange d) (e := e) (by simp)
  refine ⟨fun a => read a.1,fun i a => (F i a.1,a.2),?_,fun b a => toggle b a.1,?_,?_⟩
  · intro y ne
    exact sync (fun i => (y i).1) (left_ne_zero_of_mul ne)
  · funext y
    exact congrArg (fun t => t * w.data (fun i => (y i).2)) (congrFun fix (fun i => (y i).1))
  · intro s b
    have small : (letters z (tipAt e s)).card ≤ 2 :=
      (block_letters K (List.finRange d) e s).trans (by simp)
    exact (fixed_pair_letters z w (tipAt e s) read b
      (fun _ ha _ hb => unique_live_letter read F fix (toggle s) small ha hb)).trans
        (power_letters K n e s)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
