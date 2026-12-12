import DeltaCircuitAlgebraicComplexity.ValiantGridOrientedProbe

/-! Retain a single list before choosing any endpoint orientation.
For every probe a member attains at least the average rank required by the sum. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {d k : ℕ} {A K Q : Type} [Field K] [Fintype A] [Fintype Q]
  {c B : ℝ} {f : Tensor (Arena d) A K}

def Within (c B : ℝ) (f : Tensor (Arena d) A K) : Prop :=
  ∃ z p, Stock d K c z p ∧ p ≤ B ∧ Locally z (box f)

theorem Capped.list (a : Capped d K c A B f k) :
    ∃ l : List (Tensor (Arena d) A K),
      l.length = k ∧ l.sum = f ∧ ∀ v ∈ l, Within c B v := by
  induction a with
  | zero => exact ⟨[],rfl,rfl,by simp⟩
  | @term u t h le =>
    obtain ⟨z,s,m⟩ := h
    refine ⟨[u],rfl,by simp,?_⟩
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact ⟨z,t,s,le,m⟩
  | @plus u v i j _ _ il ir =>
    obtain ⟨l,hl,el,bl⟩ := il
    obtain ⟨r,hr,er,br⟩ := ir
    refine ⟨l ++ r,by simp [hl,hr],by rw [List.sum_append,el,er],?_⟩
    exact fun v hv => (List.mem_append.mp hv).elim (bl v) (br v)

omit [Fintype A] in
theorem sample_list_bound (w : Q → Q → Arena d → A) (l : List (Tensor (Arena d) A K))
    (n : ℕ) (le : ∀ v ∈ l, (sampled w v).rank ≤ n) :
    (sampled w l.sum).rank ≤ l.length * n := by
  induction l with
  | nil =>
    have eq : sampled w (0 : Tensor (Arena d) A K) = 0 := rfl
    simp [eq]
  | cons a l ih =>
    rw [List.length_cons,add_comm l.length,add_mul,one_mul,List.sum_cons]
    exact (rank_plus (sampled w a) (sampled w l.sum)).trans
      (Nat.add_le_add (le a (by simp)) (ih fun v hv => le v (by simp [hv])))

omit [Fintype A] in
theorem sample_list_pick (w : Q → Q → Arena d → A) (l : List (Tensor (Arena d) A K))
    (pos : 0 < (sampled w l.sum).rank) :
    ∃ v ∈ l, (sampled w l.sum).rank ≤ l.length * (sampled w v).rank := by
  classical
  have ne : l.toFinset.Nonempty := by
    cases l with
    | nil => exact (Nat.not_lt_zero _ (pos.trans_le
        (sample_list_bound w [] 0 (by simp)))).elim
    | cons a l => exact ⟨a,by simp⟩
  obtain ⟨v,hv,top⟩ := Finset.exists_max_image l.toFinset (fun u => (sampled w u).rank) ne
  exact ⟨v,List.mem_toFinset.mp hv,sample_list_bound w l _ fun u hu =>
    top u (List.mem_toFinset.mpr hu)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
