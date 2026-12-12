import DeltaCircuitAlgebraicComplexity.ValiantEndResponse

/-! The same two trees that meet every address-capacity inequality
cannot realize the three-slot response, even for two states. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Matching
open Mixed Profile

variable {Q K : Type} [Field K]

def triple (a b i j k l : Q) : ℕ → Q × Q
  | 0 => (i,b)
  | 1 => (k,j)
  | _+2 => (a,l)

private theorem join_zero (s t : Profile ℕ) (x : ℕ → Var ℕ Q)
    (f : Decoder (Var ℕ Q) K (.node 0 s t)) :
    contract x (.node 0 s t) f =
      contract x s (f 0).1 * contract x t (f 0).2 := by
  rw [contract, Finset.sum_eq_single (0 : Fin (2^0))]
  · intro r _ hr
    exact (hr (Fin.ext (by have hr' := r.isLt; norm_num at hr'; omega))).elim
  · simp

theorem no_decoders [Nontrivial Q] (a b : Q) (w : ℕ)
    (f : Decoder (Var ℕ Q) K (lastPair w 2))
    (p : Decoder (Var ℕ Q) K (lastFree w 2)) :
    ¬ ∀ e, target K (List.range 3) a b e =
      localSum (lastPair w 2) (List.range 3) f (pick e) +
      localSum (lastFree w 2) (List.range 3) p (pick e) := by
  classical
  intro eq
  obtain ⟨left, right⟩ := admissible w 2
  let u : Q → K := fun i => (f 0).1 (0,i,b)
  let v : Q → K := fun l => (p 0).2 (2,a,l)
  let g : Q → Q → Q → K := fun j k l =>
    contract (pick (triple a b a j k l)) (pair w 1) (f 0).2
  let h : Q → Q → Q → K := fun i j k =>
    contract (pick (triple a b i j k a)) (pair w 0) (p 0).1
  apply two_ends u v g h
  intro i j k l
  have r := eq (triple a b i j k l)
  rw [localSum_eq _ _ left.order List.nodup_range,
    localSum_eq _ _ right.order List.nodup_range] at r
  have val : target K (List.range 3) a b (triple a b i j k l) =
      if j = i ∧ l = k then 1 else 0 := by
    simp [target, show List.range 3 = [0,1,2] by decide, wires, triple]
  rw [val] at r
  let x := pick (triple a b i j k l)
  exact r.trans (congrArg₂ (· + ·) (join_zero (.tip 0) (pair w 1) x f)
    (join_zero (pair w 0) (.tip 2) x p))

theorem capacity_gap [Fintype Q] [Nontrivial Q] (a b : Q) {w : ℕ}
    (hq : Fintype.card Q ≤ 2^w) :
    (∀ c, Fintype.card Q ^ (boundary c 2).card ≤
      2 ^ crossBits c (lastPair w 2) + 2 ^ crossBits c (lastFree w 2)) ∧
    ¬ ∃ (f : Decoder (Var ℕ Q) K (lastPair w 2))
        (p : Decoder (Var ℕ Q) K (lastFree w 2)),
      ∀ e, target K (List.range 3) a b e =
        localSum (lastPair w 2) (List.range 3) f (pick e) +
        localSum (lastFree w 2) (List.range 3) p (pick e) := by
  refine ⟨covers hq 2, ?_⟩
  rintro ⟨f, p, eq⟩
  exact no_decoders a b w f p eq

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Matching
