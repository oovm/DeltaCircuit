import DeltaCircuitAlgebraicComplexity.ValiantLocalDecoder

/-! Independent address at each internal node, shared precisely down its
subtree. The resulting ordinary sum of products has local factors. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Mixed.Profile

variable {I σ K : Type} [Field K]

def Labels : Profile I → Type
  | .tip _ => Unit
  | .node j a b => Fin (2^j) × Labels a × Labels b

@[instance_reducible] def labelSpace : (s : Profile I) → Fintype s.Labels
  | .tip _ => inferInstanceAs (Fintype Unit)
  | .node j a b =>
    letI := labelSpace a
    letI := labelSpace b
    inferInstanceAs (Fintype (Fin (2^j) × Labels a × Labels b))

attribute [instance] labelSpace

open scoped Classical in
def traceAt (i : I) : (s : Profile I) → Labels s → List ℕ
  | .tip _, _ => []
  | .node _ a b, r =>
    r.1.val :: (if i ∈ a.slots then traceAt i a r.2.1 else traceAt i b r.2.2)

open scoped Classical in
def factor (i : I) : (s : Profile I) → Decoder σ K s → Labels s → σ → K
  | .tip _, f, _ => f
  | .node _ a b, f, r =>
    if i ∈ a.slots then factor i a (f r.1).1 r.2.1 else factor i b (f r.1).2 r.2.2

omit [Field K] in
theorem factor_local (i : I) (s : Profile I) (f : Decoder σ K s) (u v : Labels s)
    (e : traceAt i s u = traceAt i s v) : factor i s f u = factor i s f v := by
  induction s with
  | tip => rfl
  | node j a b il ir =>
    obtain ⟨r, l, t⟩ := u
    obtain ⟨r', l', t'⟩ := v
    simp only [traceAt, List.cons.injEq] at e
    have eq : r = r' := Fin.ext e.1
    subst r'
    by_cases hi : i ∈ a.slots
    · simp only [factor, hi, ↓reduceIte]
      exact il _ _ _ (by simpa [hi] using e.2)
    · simp only [factor, hi, ↓reduceIte]
      exact ir _ _ _ (by simpa [hi] using e.2)

def pureValue (x : I → σ) (s : Profile I) (f : Decoder σ K s) (r : Labels s) :=
  (s.slots.map fun i => factor i s f r (x i)).prod

theorem pure_node (x : I → σ) (j : ℕ) (a b : Profile I)
    (nd : (a.slots ++ b.slots).Nodup) (f : Decoder σ K (.node j a b))
    (r : Fin (2^j)) (u : Labels a) (v : Labels b) :
    pureValue x (.node j a b) f (r,u,v) =
      pureValue x a (f r).1 u * pureValue x b (f r).2 v := by
  unfold pureValue
  rw [slots, List.map_append, List.prod_append]
  congr 1
  · apply congrArg List.prod
    apply List.map_congr_left
    intro i hi
    simp [factor, hi]
  · apply congrArg List.prod
    apply List.map_congr_left
    intro i hi
    have ni : i ∉ a.slots := fun ha => (List.nodup_append.mp nd).2.2 i ha i hi rfl
    simp [factor, ni]

theorem tensor_sum (x : I → σ) (s : Profile I) (f : Decoder σ K s)
    (nd : s.slots.Nodup) :
    contract x s f = ∑ r : Labels s, pureValue x s f r := by
  induction s with
  | tip i =>
    change f (x i) = ∑ _ : Unit, f (x i) * 1
    simp
  | node j a b il ir =>
    rw [slots] at nd
    have parts := List.nodup_append.mp nd
    rw [contract]
    change _ = ∑ r : Fin (2^j) × Labels a × Labels b, pureValue x (.node j a b) f r
    refine Eq.trans ?_ (Fintype.sum_prod_type
      (fun r : Fin (2^j) × Labels a × Labels b => pureValue x (.node j a b) f r)).symm
    apply Finset.sum_congr rfl
    intro r _
    rw [il _ parts.1, ir _ parts.2.1, Finset.sum_mul]
    refine Eq.trans ?_ (Fintype.sum_prod_type
      (fun z : Labels a × Labels b => pureValue x (.node j a b) f (r, z))).symm
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => (pure_node x j a b nd f r u v).symm)

end DeltaCircuit.AlgebraicComplexity.Valiant.Mixed.Profile
