import DeltaCircuitAlgebraicComplexity.ValiantGridLiveDecomposition
import DeltaCircuitAlgebraicComplexity.ValiantGridWordTarget

/-! Use only occupied letters in the matched-row estimate. The mismatch
space is computed after the same common mask, with the original stocks. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K A : Type} [Field K] [Fintype A] {e : Fin d}
  {x : Tensor (Arena d) A K} {f : Fin k → Tensor (Arena d) A K}
  {p q B : ℝ} {read : A → Bool} {F : Arena d → A → A}

def liveMismatch (x : Tensor (Arena d) A K) (f : Fin k → Tensor (Arena d) A K)
    (e : Fin d) (read : A → Bool) (s b : Bool) :=
  jointRows (tipAt e s) (fun i =>
    keepEnds e read {s} (!b) (keepEnds e read {!s} b (livePart x (f i))))

theorem live_row_budget [Nonempty A] {s b : Bool} {m : ℕ}
    (h : MatchedIndependent e read (fun i => livePart x (f i)) s b)
    (count : ((letters (box x) (tipAt e s)).filter fun a => read a = b).card ≤ m)
    (z : Fin k → Format (Arena d) K) (loc : ∀ i, Locally (z i) (box (f i))) :
    k + m * Module.finrank K (liveMismatch x f e read s b) ≤
      m * ∑ i, levelRank (atLeg (tipAt e s)) 1 (z i) := by
  classical
  let u := fun i => keepEnds e read {!s} b (livePart x (f i))
  let a := fun i => keepEnds e read {s} b (u i)
  let g := fun i => keepEnds e read {s} (!b) (u i)
  let P : Finset A := (letters (box x) (tipAt e s)).filter fun v => read v = b
  have occ (i : Fin k) (v : A) (out : v ∉ P) : legRow (tipAt e s) v (a i) = 0 := by
    funext y
    let w := Function.update y (tipAt e s) v
    change keepEnds e read {s} b (keepEnds e read {!s} b (livePart x (f i))) w = 0
    have eq : w (tipAt e s) = v := Function.update_self ..
    rw [keep_one,eq]
    split
    · rename_i hit
      have miss : w (tipAt e s) ∉ letters (box x) (tipAt e s) := by
        rw [eq]
        exact fun hv => out (Finset.mem_filter.mpr ⟨hv,hit⟩)
      rw [keep_one,livePart_zero x (f i) (tipAt e s) w miss]
      simp
    · rfl
  have cap := row_capacity (tipAt e s) a g h (fun v => v ∈ P) occ
  rw [Fintype.card_coe] at cap
  have lo := cap.trans (Nat.mul_le_mul_right _ (show P.card ≤ m from count))
  have split := row_quotient_price (tipAt e s) a g u
    (jointRows_keep e read s b u) (jointRows_keep e read s (!b) u)
  have price := jointRows_price (tipAt e s) u z (fun i =>
    ((loc i).comp (livePart_local x (f i))).comp (keepEnds_local e read {!s} b _))
  have total := Nat.mul_le_mul_left m (split.trans price)
  rw [Nat.mul_add] at total
  exact (Nat.add_le_add_right lo _).trans total

theorem power_live_budget (K : Type) [Field K] (n k : ℕ) (e : Fin d)
    (bit : Single 1 (allBit d K) q) (le : p ≤ B) (pay : q*p ≤ B) :
    let y := copies (fullBlock d K) (n+1)
    let := y.finite
    ∃ project : y.alphabet → Bool,
      ∀ g : Fin k → Tensor (Arena d) y.alphabet K, (∑ i, g i) = y.data →
      Essential B g → (∀ i, Within 1 p (g i)) →
      ∀ z : Fin k → Format (Arena d) K, (∀ i, Locally (z i) (box (g i))) →
      ∀ s b, k + 2^n * Module.finrank K (liveMismatch y.data g e project s b) ≤
        2^n * ∑ i, levelRank (atLeg (tipAt e s)) 1 (z i) := by
  let y := copies (fullBlock d K) (n+1)
  let := y.finite
  obtain ⟨proj,flip,sync,toggle,fix,count⟩ := fixed_power_letters K e n
  refine ⟨proj,?_⟩
  intro g sum ess w z loc s b
  have h := (ess.livePart sum w le).matched_independent (fun i => (w i).livePart y.data)
    bit pay (livePart_total sum) sync toggle fix s b
  obtain ⟨Q,fq,v,card,_⟩ := word_power K d (n+1)
  have nonempty : Nonempty Q := Fintype.card_pos_iff.mp (by rw [card]; positivity)
  let : Nonempty y.alphabet := nonempty.map (v (tipAt e s))
  exact live_row_budget h (count s b) z loc

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
