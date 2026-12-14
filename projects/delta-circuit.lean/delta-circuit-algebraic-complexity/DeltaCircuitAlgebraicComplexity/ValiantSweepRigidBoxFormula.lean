import DeltaCircuitAlgebraicComplexity.ValiantSweepRigidSplit

/-! The same coefficients witness a thick diagonal, a hard rectangle
for every admissible cut of one atom, and failure of global cancellation
for the two partners on that rectangle. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {a b : Q} {d m t n h p : ℕ}

def LinkedBoxes (f : Atom d t → Ports Q d → K) (m n : ℕ) : Prop :=
  ∃ i, ∀ c, Fits i c → c 0 = true → m ≤ (boundary c d).card →
    ∃ (j k : Atom d t) (L T : Ports Q d → Prop),
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (∀ x y, L x → T y → Off (join c x y)) ∧
      (∀ x y, ∑ s, boxRow f i c L T s x y = 0) ∧
      BoxHigh (boxRow f i c L T j) (Fintype.card (Atom d t) * n) ∧
      BoxHigh (boxRow f i c L T k) n ∧
      ∃ z, Off z ∧ f j z + f k z ≠ 0 ∧ ∃ l, l ≠ j ∧ l ≠ k ∧ f l z ≠ 0

omit [Fintype Q] in
theorem rigid_box_witness {g : Atom d t → Ports Q d → K} {v : Atom d t → K} {s : Atom d t}
    (rigid : Rigid g Off ∅ 0 s v) (boxes : BoxPairSource (scaleAtoms g v) m n) :
    LinkedBoxes (scaleAtoms g v) m n := by
  obtain ⟨i,hi⟩ := boxes
  refine ⟨i,fun c fits root large => ?_⟩
  obtain ⟨j,k,L,T,ij,ik,jk,off,zero,first,second⟩ := hi c fits root large
  obtain ⟨vi,vj⟩ := high_weights first
  exact ⟨j,k,L,T,ij,ik,jk,off,zero,first,second,rigid_partner_escape rigid ij ik jk vi vj⟩

def RigidBoxTable (K : Type) [Field K] (d m h p t : ℕ) (a b : Q) : Prop :=
  (∃ c, WideAt d m t c) ∧
  ∃ (g : Atom d t → Ports Q d → K) (s : Atom d t) (v : Atom d t → K), Pure g ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z) ∧
    Rigid g Off ∅ 0 s v ∧
    Thick (combine g v) m (completionBudget (Fintype.card (Atom d t))
      (Fintype.card Q ^ ((p+h)*2+1))) ∧
    LinkedBoxes (scaleAtoms g v) m (Fintype.card Q ^ h)

theorem rigid_box_table [DecidableEq Q]
    (small : Formula (entry K (List.range (d+1)) a b) (2^t))
    (long : 2^m < 2*(d+1)) (hd : m ≤ d) (wide : 11 ≤ Fintype.card Q)
    (few : allowance d t < Fintype.card Q ^ p)
    (span : m = p+(p*3+(((p+h)*2+1)*12+1)+1)) :
    RigidBoxTable K d m h p t a b := by
  obtain ⟨g,pure,eq⟩ := atom_expansion (products_of_formula List.nodup_range (by simp) small)
  obtain ⟨u,hu,root⟩ := oriented t long
  have cnt := (atom_count d t).trans_lt few
  have pos : 0 < Fintype.card Q := by omega
  let N := Fintype.card Q ^ ((p+h)*2+1)
  have budget : Fintype.card (Atom d t) * completionBudget (Fintype.card (Atom d t)) N <
      Fintype.card Q ^ m := by
    rw [span,pow_add (Fintype.card Q) p]
    exact (Nat.mul_le_mul_right _ cnt.le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (completion_scale wide cnt ((p+h)*2+1)) (pow_pos pos _))
  obtain ⟨s,v,rigid,many,source⟩ := rigid_atom_source pure eq hd (Nat.one_le_pow _ _ pos) budget
  have quiet (z) (bad : Off z) : ∑ i, scaleAtoms g v i z = 0 :=
    rigid.2.1 z bad (Finset.notMem_empty _)
  refine ⟨⟨fun i => u i.1,fun i => ⟨(hu i.1).1,root _,?_⟩⟩,g,s,v,pure,eq,rigid,many,?_⟩
  · rw [← across_card]
    exact (hu i.1).2
  exact rigid_box_witness rigid (quiet_box_pair (weighted_pure pure v) a quiet source
    (Nat.one_le_pow _ _ pos) (box_power (by omega) cnt.le))

theorem collapse_rigid_box (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ h d W : ℕ, let p := 8*k+1; let m := p+(p*3+(((p+h)*2+1)*12+1)+1)
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ allowance d t < w^p ∧
          ∀ a b : Fin w, RigidBoxTable K d m h p t a b := by
  obtain ⟨_,A,k,form⟩ := Chain.collapse small (Path.family_in_vbp K)
  refine ⟨k,fun h d W hd long => ?_⟩
  obtain ⟨w,t,wide,fit,few⟩ := Live.scale A k d (8*k+1) (W+10)
  rw [Nat.choose_self,mul_one] at few
  refine ⟨w,t,by omega,few,fun a b => ?_⟩
  obtain ⟨_,tr,cost⟩ := Path.project_formula (branch K (List.range (d+1)) a b) (form _)
  have bound : Formula (entry K (List.range (d+1)) a b) (2^t) := ⟨_,tr,cost.trans fit⟩
  apply rigid_box_table bound long hd _ _ rfl
  · rw [Fintype.card_fin]; omega
  · rw [Fintype.card_fin]; exact few

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
