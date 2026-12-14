import DeltaCircuitAlgebraicComplexity.ValiantSweepBoxCancel

/-! A formula expansion exhibits two distinct partners, tested on
one rectangle of wrong splices, for every eligible source cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {a b : Q} {d m t n u : ℕ}

def BoxPairSource (g : Atom d t → Ports Q d → K) (m n : ℕ) : Prop :=
  ∃ i, ∀ c, Fits i c → c 0 = true → m ≤ (boundary c d).card →
    ∃ (j k : Atom d t) (L T : Ports Q d → Prop),
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (∀ x y, L x → T y → Off (join c x y)) ∧
      (∀ x y, ∑ v, boxRow g i c L T v x y = 0) ∧
      BoxHigh (boxRow g i c L T j) (Fintype.card (Atom d t) * n) ∧
      BoxHigh (boxRow g i c L T k) n

omit [Fintype Q] in
theorem quiet_box_pair {g : Atom d t → Ports Q d → K} (pure : Pure g)
    (a : Q) (quiet : ∀ z, Off z → ∑ i, g i z = 0)
    (source : UnfillableSource g m u) (pos : 1 ≤ n)
    (enough : let N := Fintype.card (Atom d t) * n; N * (N+2) ≤ u) :
    BoxPairSource g m n := by
  obtain ⟨i,hi⟩ := source
  refine ⟨i,fun c fits root large => ?_⟩
  obtain ⟨j,ne,hard⟩ := hi c fits root large
  let N := Fintype.card (Atom d t) * n
  have lower : Unfillable (g i * g j) c (N*(N+2)) :=
    fun h ok r cost => lt_of_le_of_lt enough (hard h ok r cost)
  obtain ⟨L,T,off,first⟩ := unfillable_rectangle (line (fun _ => a)) lower
  have zero := quiet_box_sum quiet off i
  have major : BoxHigh (boxRow g i c L T j) (Fintype.card (Atom d t) * n) := first
  obtain ⟨k,diff,second⟩ := box_second_partner zero major
  have ik : i ≠ k := by
    rintro rfl
    have one := pure i c fits
    exact pos.not_gt (second 1 (masked_cost L T (one.mul one)))
  exact ⟨j,k,L,T,ne,ik,Ne.symm diff,off,zero,major,second⟩

omit [Fintype Q] in
theorem box_pair_of_source {g : Atom d t → Ports Q d → K} (pure : Pure g)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z)
    (source : UnfillableSource g m u) (pos : 1 ≤ n)
    (enough : let N := Fintype.card (Atom d t) * n; N * (N+2) ≤ u) :
    BoxPairSource g m n := by
  have quiet (z) (bad : Off z) : ∑ i, g i z = 0 := by
    rw [← eq,diagonal_input,ite_eq_right bad]
  exact quiet_box_pair pure a quiet source pos enough

theorem box_power {w G p h : ℕ} (wide : 3 ≤ w) (few : G ≤ w^p) :
    G*w^h * (G*w^h + 2) ≤ w^((p+h)*2+1) := by
  let N := w^(p+h)
  have pos : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
  have le : G*w^h ≤ N := by unfold N; rw [pow_add]; gcongr
  have upper : G*w^h+2 ≤ N*w := by
    have bound := Nat.mul_le_mul_left N wide
    omega
  rw [pow_succ,pow_mul,sq,mul_assoc (w^(p+h)) (w^(p+h)) w]
  exact Nat.mul_le_mul le upper

def BoxPairTable (K : Type) [Field K] (d m h t : ℕ) (a b : Q) : Prop :=
  (∃ c, WideAt d m t c) ∧
  ∃ g : Atom d t → Ports Q d → K, Pure g ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z) ∧
    BoxPairSource g m (Fintype.card Q ^ h)

theorem collapse_box_pair (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ h d W : ℕ, let p := 8*k+1; let m := p*3+(((p+h)*2+1)*12+1)+1
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ allowance d t < w^p ∧
          ∀ a b : Fin w, BoxPairTable K d m h t a b := by
  obtain ⟨k,all⟩ := collapse_unfillable small
  refine ⟨k,fun h d W hd long => ?_⟩
  obtain ⟨w,t,wide,few,tab⟩ := all ((8*k+1+h)*2+1) d (W+2) hd long
  refine ⟨w,t,by omega,few,fun a b => ?_⟩
  obtain ⟨existsCut,g,pure,eq,hard⟩ := tab a b
  refine ⟨existsCut,g,pure,eq,box_pair_of_source pure eq hard ?_ ?_⟩
  · rw [Fintype.card_fin]
    exact Nat.one_le_pow _ _ (by omega)
  · simp only [Fintype.card_fin]
    exact box_power (by omega) ((atom_count d t).trans few.le)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
