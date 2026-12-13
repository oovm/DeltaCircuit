import DeltaCircuitAlgebraicComplexity.ValiantGridGroupSelectors

/-! The signal alphabet is finite even though source trees have no size bound.
The same signal cannot be sold at two prices, by its projected mean. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal
variable {d : ℕ} {K : Type} [Field K] {p q : ℝ} {x : Format (Arena d) K}

theorem Supply.unique_price (a : Supply d K 1 x p) (b : Supply d K 1 x q) : p = q := by
  apply le_antisymm
  · exact (Real.log_le_log_iff a.pos b.pos).mp (by
      simpa only [one_mul] using (b.mean zero_lt_one).le (a.mean zero_lt_one) (.id _))
  · exact (Real.log_le_log_iff b.pos a.pos).mp (by
      simpa only [one_mul] using (a.mean zero_lt_one).le (b.mean zero_lt_one) (.id _))

theorem Supply.discard (h : Supply d K 1 x p) : Locally x (oneBox _ _) := by
  let i : Arena d := .inl (0,0)
  cases h with
  | target e => exact extract_unit (A := Bool) i _ (signal_ne K (0 : Grid d)
      (s := fun j : Site d => j = .inr (e,false) ∨ j = .inr (e,true))
      ⟨.inr (e,false),Or.inl rfl⟩)
  | diagonal g s fits => exact extract_unit (A := Bool) i _ (signal_ne K g (member_exists s fits))
  | link g a => exact extract_unit (A := Bool) i _ (signal_ne K g
      (s := fun j : Site d => j = .inl (endpoint a) ∨ j = .inr a)
      ⟨.inr a,Or.inr rfl⟩)

def Kind (d : ℕ) (K : Type) [Field K] :=
  {S : Finset (Arena d) // ∃ p, Supply d K 1 (tag K (· ∈ S)) p}

instance kindFinite : Fintype (Kind d K) := by
  classical
  unfold Kind
  infer_instance
instance kindDecEq : DecidableEq (Kind d K) := Classical.typeDecidableEq _

def Kind.item (a : Kind d K) := tag K (· ∈ a.val)
def Kind.price (a : Kind d K) := Classical.choose a.property
def Kind.weight (a : Kind d K) := Real.log a.price

theorem Kind.buy (a : Kind d K) : Supply d K 1 a.item a.price :=
  Classical.choose_spec a.property

theorem Kind.nonneg (a : Kind d K) : 0 ≤ a.weight :=
  Real.log_nonneg (a.buy.scale_one zero_lt_one).1

theorem Supply.classify (a : Supply d K 1 x p) : ∃ t : Kind d K, t.item = x ∧ t.price = p := by
  classical
  have rep : ∃ S : Arena d → Prop, x = tag K S := by
    cases a <;> exact ⟨_,rfl⟩
  obtain ⟨S,rfl⟩ := rep
  let T := Finset.univ.filter S
  have eq : (fun i => i ∈ T) = S := by funext i; simp [T]
  let t : Kind d K := ⟨T,p,by rw [eq]; exact a⟩
  have same : t.item = tag K S := congrArg (tag K) eq
  exact ⟨t,same,t.buy.unique_price (by rw [same]; exact a)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
