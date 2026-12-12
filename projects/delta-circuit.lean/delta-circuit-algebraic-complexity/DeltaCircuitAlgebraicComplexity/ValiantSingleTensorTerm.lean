import DeltaCircuitAlgebraicComplexity.ValiantFlatCriterion

/-! Independent local images of stock products can be joined into one
term. In particular, a branch can stop and buy all remaining targets. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid

variable {d : ℕ} {K : Type} [Field K] {c p q : ℝ}
  {x y z u : Format (Arena d) K}

theorem Locally.id (x : Format (Arena d) K) : Locally x x := by
  classical
  let := x.finite
  exact ⟨_,Idle.identity_action x.data⟩

theorem Locally.comp (a : Locally x y) (b : Locally y z) : Locally x z := by
  let := x.finite
  let := y.finite
  exact Restricts.then_map (x := x.data) (y := y.data) (z := z.data) a b

theorem Locally.product (a : Locally x y) (b : Locally z u) :
    Locally (x.pair z) (y.pair u) := by
  let := x.finite
  let := z.finite
  change Restricts x.data y.data at a
  change Restricts z.data u.data at b
  obtain ⟨L,hL⟩ := a
  obtain ⟨M,hM⟩ := b
  have eq := action_pair x.data z.data L M
  rw [hL,hM] at eq
  exact ⟨_,eq⟩

theorem Locally.rename (e : y.alphabet ≃ x.alphabet)
    (h : ∀ v, y.data v = x.data (fun i => e (v i))) : Locally x y := by
  let := x.finite
  let := y.finite
  change Restricts x.data y.data
  rw [← show (fun v : Arena d → y.alphabet => x.data (fun i => e (v i))) = y.data
    from (funext h).symm]
  exact Blocks.select e.toEmbedding x.data

def Single (c : ℝ) (x : Format (Arena d) K) (p : ℝ) :=
  ∃ z, Stock d K c z p ∧ Locally z x

theorem Single.adjoin (h : Single c x p) (b : Supply d K c y q) :
    Single c (x.pair y) (q*p) := by
  obtain ⟨z,s,f⟩ := h
  exact ⟨_,.push s b, f.product (.id _)⟩

theorem Single.stock (h : Single c x p) (b : Stock d K c y q) :
    Single c (x.pair y) (p*q) := by
  induction b with
  | empty =>
    rw [mul_one]
    obtain ⟨z,s,f⟩ := h
    exact ⟨z,s,f.comp (.rename (Equiv.prodPUnit x.alphabet) (fun _ => mul_one _))⟩
  | @push v w r t _ a ih =>
    obtain ⟨z,s,f⟩ := ih.adjoin a
    rw [mul_left_comm p t r]
    exact ⟨z,s,f.comp (.rename (Equiv.prodAssoc x.alphabet v.alphabet w.alphabet).symm
      (fun _ => (mul_assoc _ _ _).symm))⟩

theorem Single.pair (a : Single c x p) (b : Single c y q) :
    Single c (x.pair y) (p*q) := by
  obtain ⟨z,s,f⟩ := b
  obtain ⟨v,t,g⟩ := a.stock s
  exact ⟨v,t,g.comp ((Locally.id x).product f)⟩

theorem Targets.single_term (a : Targets d K c x p) : Single c x p := by
  induction a with
  | empty => exact ⟨_,.empty,.id _⟩
  | single e =>
    have h : Single c (oneBox (Arena d) K) 1 := ⟨_,.empty,.id _⟩
    obtain ⟨v,s,f⟩ := h.adjoin (.target e)
    rw [mul_one] at s
    exact ⟨v,s,f.comp (.rename (Equiv.punitProd _).symm (fun _ => (one_mul _).symm))⟩
  | pair _ _ i j => exact i.pair j

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
