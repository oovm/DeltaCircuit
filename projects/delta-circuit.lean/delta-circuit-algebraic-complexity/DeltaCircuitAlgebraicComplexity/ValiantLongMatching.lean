import DeltaCircuitAlgebraicComplexity.ValiantPrefixBatch
import DeltaCircuitAlgebraicComplexity.ValiantCutBarrier

/-! Two distinct prefix cuts suffice to rule out staggered matchings
on chains of any length, even with unlimited labels within each pair. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain
open Mixed Profile

variable {K Q : Type} [Field K] [Fintype Q]

namespace Prefix

theorem two_batches {d m n : ℕ} (a b : Q) (i j : Fin d) (ne : i ≠ j)
    {f g : Input Q → K} (left : PreRank (i.val+1) f m) (right : PreRank (j.val+1) g n)
    (eq : ∀ e, target K (List.range (d+1)) a b e = f e + g e) :
    Fintype.card Q ≤ m ∨ Fintype.card Q ≤ n := by
  let F (k : Fin d) := if k = i then f else if k = j then g else fun _ => 0
  let N (k : Fin d) := if k = i then m else if k = j then n else 0
  have cost (k : Fin d) : PreRank (k.val+1) (F k) (N k) := by
    by_cases ki : k = i
    · subst k
      simpa [F, N] using left
    by_cases kj : k = j
    · subst k
      simpa [F, N, ki] using right
    simp only [F, N, ki, kj, ↓reduceIte]
    exact Separated.zero
  have total (e : Input Q) : target K (List.range (d+1)) a b e = ∑ k, F k e := by
    have entry (k : Fin d) :
        F k e = (if k = i then f e else 0) + (if k = j then g e else 0) := by
      by_cases ki : k = i
      · simp [F, ki, ne]
      · by_cases kj : k = j <;> simp [F, ki, kj, ne.symm]
    simp_rw [entry, Finset.sum_add_distrib]
    simpa using eq e
  obtain ⟨k, hk⟩ := lower d a b F N cost total
  unfold N at hk
  split at hk
  · exact Or.inl hk
  · split at hk
    · exact Or.inr hk
    · exact Or.inl (hk.trans (Nat.zero_le _))

omit [Fintype Q] in
theorem single_cost {d h i : ℕ} (a : Q) {s : Profile ℕ}
    (ok : AdmissibleGroup (List.range (d+1)) h s)
    (zero : crossBits (cut i) s = 0) (f : Decoder (Var ℕ Q) K s) :
    PreRank i (fun e => localSum s (List.range (d+1)) f (pick e)) 1 := by
  have bound := cut_factorization (List.nodup_range (n := d+1)) (local_splice i)
    (fun _ => (a,a)) (fun _ => (a,a)) [⟨s,f⟩] (h := h) (by simpa using ok)
  simpa [PreRank, capacity, Group.table, zero] using bound

end Prefix

namespace Matching
open Prefix

private theorem initial (w d : ℕ) : crossBits (cut (d+1)) (lastPair w d) = 0 := by
  have mono : Mono (cut (d+1)) (lastPair w d) := by
    refine ⟨false, fun i hi => ?_⟩
    have lt := List.mem_range.mp ((admissible w d).1.order.mem_iff.mp hi)
    simp [cut, Nat.not_le.mpr lt]
  generalize lastPair w d = t at mono ⊢
  cases t with
  | tip => rfl
  | node => rw [crossBits, ite_eq_left mono]

theorem no_long_decoders [Nontrivial Q] (a b : Q) (w d : ℕ)
    (f : Decoder (Var ℕ Q) K (lastPair w (d+2)))
    (g : Decoder (Var ℕ Q) K (lastFree w (d+2))) :
    ¬ ∀ e, target K (List.range (d+3)) a b e =
      localSum (lastPair w (d+2)) (List.range (d+3)) f (pick e) +
      localSum (lastFree w (d+2)) (List.range (d+3)) g (pick e) := by
  intro eq
  have z₁ : crossBits (cut (d+1)) (lastPair w (d+2)) = 0 := by
    rw [lastPair, free_join, initial, pair_bits]
    simp [cut]
  have z₂ : crossBits (cut (d+2)) (lastFree w (d+2)) = 0 := by
    rw [lastFree, free_join, initial, crossBits]
  obtain ⟨p, r⟩ := admissible w (d+2)
  have one := two_batches a b (d := d+2) ⟨d, by omega⟩ ⟨d+1, by omega⟩
    (by simp) (single_cost a p z₁ f) (single_cost a r z₂ g) eq
  exact (Fintype.one_lt_card (α := Q)).not_ge (or_self_iff.mp one)

end Matching
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain
