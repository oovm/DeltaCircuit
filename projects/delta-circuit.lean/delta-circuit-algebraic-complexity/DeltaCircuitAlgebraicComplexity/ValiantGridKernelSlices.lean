import DeltaCircuitAlgebraicComplexity.ValiantGridBlockWitness

/-! Fixing the row addresses on one side of a cut turns each summand
of a sliced kernel into a one-sided matrix operation on the other side. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {d : ℕ} {A K : Type} [Field K] [Fintype A] [Nonempty A]
  {s b : Finset (Fin d)} {σ : Fin d → Bool} {h : Arena d → ℝ} {u : ℝ}
  {f : Tensor (Arena d) A K} {r : ℕ}

def kernelPart (b : Finset (Fin d)) (σ : Fin d → Bool) (v : (b → A) → K) (z : b → A)
    (g : (b → A) → b → A) (f : Tensor (Arena d) A K) : Tensor (Arena d) A K :=
  fun y => ∑ x, v x * f (blockView b σ (g x) z y)

def variableSide (b : Finset (Fin d)) (σ : Fin d → Bool) (h : Arena d → ℝ) (u : ℝ)
    (g : (b → A) → b → A) : Prop :=
  (∀ e : b, ¬h (tipAt e (σ e)) < u → ∀ x y, g x e = g y e) ∨
  (∀ e : b, h (tipAt e (σ e)) < u → ∀ x y, g x e = g y e)

theorem LiveBound.part (cap : LiveBound s h u f r)
    (g : (b → A) → b → A) (same : variableSide b σ h u g)
    (v : (b → A) → K) (z : b → A) :
    LiveBound (s \ b) h u (kernelPart b σ v z g f) r := by
  classical
  intro X Y fx fy nx ny w dep
  rcases same with left | right
  · let p (a : (b → A) × X) (y : Y) := blockView b σ (g a.1) z (w a.2 y)
    have ok : LiveRead s h u p := by
      intro e es j a a' y y'
      by_cases eb : e ∈ b
      · by_cases eq : j = σ e
        · subst j
          simp only [p,block_view_tip,dite_eq_left eb,↓reduceIte]
          exact ⟨fun _ => trivial,fun n => left ⟨e,eb⟩ n a.1 a'.1⟩
        · simp [p,block_view_tip,eb,eq]
      · simpa only [p,block_view_tip,dite_eq_right eb] using
          dep e (Finset.mem_sdiff.mpr ⟨es,eb⟩) j a.2 a'.2 y y'
    exact (joint_rows (Matrix.of fun a y => f (p a y)) v).trans (cap _ _ p ok)
  · let p (x : X) (a : (b → A) × Y) := blockView b σ (g a.1) z (w x a.2)
    have ok : LiveRead s h u p := by
      intro e es j x x' a a'
      by_cases eb : e ∈ b
      · by_cases eq : j = σ e
        · subst j
          simp only [p,block_view_tip,dite_eq_left eb,↓reduceIte]
          exact ⟨fun n => right ⟨e,eb⟩ n a.1 a'.1,fun _ => trivial⟩
        · simp [p,block_view_tip,eb,eq]
      · simpa only [p,block_view_tip,dite_eq_right eb] using
          dep e (Finset.mem_sdiff.mpr ⟨es,eb⟩) j x x' a.2 a'.2
    exact (joint_cols (Matrix.of fun x a => f (p x a)) v).trans (cap _ _ p ok)

omit [Fintype A] [Nonempty A] in
theorem sum_live {J : Type} [Fintype J] (p : J → Tensor (Arena d) A K)
    (bound : ∀ j, LiveBound s h u (p j) r) :
    LiveBound s h u (∑ j, p j) (Fintype.card J * r) := by
  classical
  intro X Y fx fy nx ny w dep
  have le (t : Finset J) :
      (Matrix.of fun x y => (∑ j ∈ t, p j) (w x y)).rank ≤ t.card * r := by
    induction t using Finset.induction_on with
    | empty =>
      have zero : (Matrix.of fun x y => (0 : Tensor (Arena d) A K) (w x y)) = 0 := rfl
      rw [Finset.sum_empty,zero,rank_zero]
      exact Nat.zero_le _
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha,add_mul,one_mul,add_comm _ r]
      exact (rank_plus (Matrix.of fun x y => p a (w x y))
        (Matrix.of fun x y => (∑ j ∈ t, p j) (w x y))).trans
        (Nat.add_le_add (bound a _ _ w dep) ih)
  exact le Finset.univ

theorem LiveBound.sliced {J : Type} [Fintype J] (cap : LiveBound s h u f r)
    (tag : (b → A) → J) (fill : J → (b → A) → b → A)
    (recover : ∀ x, fill (tag x) x = x)
    (same : ∀ j, variableSide b σ h u (fill j))
    (v : (b → A) → K) (z : b → A) :
    LiveBound (s \ b) h u (contractBlock b σ v z f) (Fintype.card J * r) := by
  classical
  let p (j : J) := kernelPart b σ (fun x => if tag x = j then v x else 0) z (fill j) f
  have eq : contractBlock b σ v z f = ∑ j, p j := by
    funext y
    simp only [contractBlock,Finset.sum_apply,p,kernelPart]
    rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [ite_mul,recover]
  rw [eq]
  exact sum_live p (fun j => cap.part _ (same j) _ _)

theorem LiveBound.fixed_side (cap : LiveBound s h u f r)
    (T : Finset b) (side : (∀ e : b, ¬h (tipAt e (σ e)) < u → e ∈ T) ∨
      (∀ e : b, h (tipAt e (σ e)) < u → e ∈ T))
    (v : (b → A) → K) (z : b → A) :
    LiveBound (s \ b) h u (contractBlock b σ v z f) ((Fintype.card A)^T.card * r) := by
  classical
  let tag := fun (x : b → A) (e : T) => x e.val
  let fill := fun (j : T → A) (x : b → A) (e : b) => if he : e ∈ T then j ⟨e,he⟩ else x e
  have eq (x : b → A) : fill (tag x) x = x := by funext e; simp [fill,tag]
  have same (j) : variableSide b σ h u (fill j) := by
    rcases side with col | row
    · exact Or.inl fun e he x y => by simp [fill,col e he]
    · exact Or.inr fun e he x y => by simp [fill,row e he]
  simpa only [Fintype.card_fun,Fintype.card_coe] using cap.sliced tag fill eq same v z

def splitLoss (b : Finset (Fin d)) (σ : Fin d → Bool) (h : Arena d → ℝ) (u : ℝ) : ℕ :=
  min (Finset.univ.filter fun e : b => h (tipAt e (σ e)) < u).card
    (Finset.univ.filter fun e : b => ¬h (tipAt e (σ e)) < u).card

theorem LiveBound.split (cap : LiveBound s h u f r)
    (v : (b → A) → K) (z : b → A) (σ : Fin d → Bool) :
    LiveBound (s \ b) h u (contractBlock b σ v z f)
      ((Fintype.card A)^(splitLoss b σ h u) * r) := by
  unfold splitLoss
  rcases le_total (Finset.univ.filter fun e : b => h (tipAt e (σ e)) < u).card
      (Finset.univ.filter fun e : b => ¬h (tipAt e (σ e)) < u).card with le | le
  · rw [min_eq_left le]
    exact cap.fixed_side _ (Or.inr fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩) v z
  · rw [min_eq_right le]
    exact cap.fixed_side _ (Or.inl fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩) v z

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
