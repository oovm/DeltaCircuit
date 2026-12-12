import DeltaCircuitAlgebraicComplexity.ValiantPowerCriterion

/-! Complete a target by adjoining a single product, then applying one
local decoder. This preserves the number of summands exactly. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K A B : Type} [Field K] [Fintype A] [Fintype B]
  {c p q r b : ℝ} {n : ℕ} {u v x y : Format (Arena d) K}

theorem Capped.decode {a : Tensor (Arena d) A K} (h : Capped d K c A b a n)
    (L : Arena d → A → B → K) : Capped d K c B b (action a L) n := by
  induction h with
  | zero => rw [action_zero]; exact .zero
  | @term f t s le =>
    obtain ⟨z,g,m⟩ := s
    have map : Locally (box f) (box (action f L)) := ⟨L,rfl⟩
    exact .term ⟨z,g,m.comp map⟩ le
  | plus _ _ i j => rw [action_add]; exact .plus i j

theorem UnderCap.local_image (h : UnderCap c x b n) (f : Locally x y) :
    UnderCap c y b n := by
  let := x.finite
  let := y.finite
  change Restricts x.data y.data at f
  obtain ⟨L,e⟩ := f
  change Capped d K c y.alphabet b y.data n
  rw [← e]
  exact Capped.decode (A := x.alphabet) h L

def Completion (c : ℝ) (x : Format (Arena d) K) (p : ℝ)
    (y : Format (Arena d) K) (q : ℝ) : Prop :=
  ∃ z t, Single c z t ∧ Locally (z.pair x) y ∧ t*p = q

theorem Completion.transfer (g : Completion c x p y q) (h : UnderCap c x b n) :
    ∃ t : ℝ, 0 < t ∧ t*p = q ∧ UnderCap c y (t*b) n := by
  obtain ⟨z,t,s,f,e⟩ := g
  let := z.finite
  let := x.finite
  have a : UnderCap c (z.pair x) (t*b) n :=
    Capped.prefix_term (A := z.alphabet) (B := x.alphabet) (x := z.data) (y := x.data) h s
  exact ⟨t,s.pos,e,a.local_image f⟩

theorem Completion.refl (c : ℝ) (x : Format (Arena d) K) (p : ℝ) :
    Completion c x p x p := by
  refine ⟨oneBox _ _,1,⟨_,.empty,.id _⟩,?_,one_mul _⟩
  exact .rename (Equiv.punitProd x.alphabet).symm (fun _ => (one_mul _).symm)

theorem Completion.transport (g : Completion c x p y q) (f : Locally y u) (e : q = r) :
    Completion c x p u r := by
  obtain ⟨z,t,s,m,w⟩ := g
  exact ⟨z,t,s,m.comp f,w.trans e⟩

theorem Locally.shuffle (z w x y : Format (Arena d) K) :
    Locally ((z.pair w).pair (x.pair y)) ((z.pair x).pair (w.pair y)) := by
  let e : (z.alphabet × x.alphabet) × (w.alphabet × y.alphabet) ≃
      (z.alphabet × w.alphabet) × (x.alphabet × y.alphabet) :=
    ⟨fun a => ((a.1.1,a.2.1),a.1.2,a.2.2),fun a => ((a.1.1,a.2.1),a.1.2,a.2.2),
      fun _ => rfl, fun _ => rfl⟩
  exact .rename e (fun _ => mul_mul_mul_comm _ _ _ _)

theorem Completion.pair {s : ℝ} (a : Completion c x p u q) (h : Completion c y r v s) :
    Completion c (x.pair y) (p*r) (u.pair v) (q*s) := by
  obtain ⟨z,t,f,m,rfl⟩ := a
  obtain ⟨w,l,g,k,rfl⟩ := h
  exact ⟨_,_,f.pair g,(Locally.shuffle z w x y).comp (m.product k),
    mul_mul_mul_comm _ _ _ _⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
