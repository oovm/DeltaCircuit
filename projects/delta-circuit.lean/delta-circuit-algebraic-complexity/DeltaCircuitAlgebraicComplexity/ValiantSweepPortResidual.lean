import DeltaCircuitAlgebraicComplexity.ValiantSweepPortCode

/-! Charge only the part that survives all endpoint differences.
Individual nuisance terms may ignore different ports. A single
exception list in the source table cannot spoil more encoded tests
than its cardinality, regardless of the number of difference terms. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W X K I : Type} [Field K] {d b p r q : ℕ} {c : Side}
  {A S : Finset (Fin d)} {F G : Ports W d → K}

theorem contrast_add (C : PortCode X W) (F G : Ports W d → K) :
    contrast C (F+G) = contrast C F + contrast C G := by
  funext z
  simp only [Pi.add_apply,code_delta,mul_add,sum_add_distrib]

theorem blind_sum [Fintype I] (C : PortCode X W) (f : I → Ports W d → K)
    (blind : ∀ i, ∃ j, ∀ z, f i (pin C.left C.right j z) = f i z) :
    contrast C (fun z => ∑ i, f i z) = 0 := by
  funext z
  rw [← code_total]
  apply sum_eq_zero
  intro i _
  obtain ⟨j,h⟩ := blind i
  rw [code_blind C j h]
  rfl

variable [Fintype X]

theorem Incompatible.no_common {f g : Ports X d → K}
    (hard : Incompatible A S c c b p r q f) (low : Readable c b g) :
    ∃ B ∈ ({A,S} : Finset (Finset (Fin d))), ∃ T ⊆ B, B.card ≤ T.card+2*p ∧
      Fintype.card X^(d+r) < (missesOn f g T).card := by
  by_contra! few
  have fit (B) (hb : B ∈ ({A,S} : Finset (Finset (Fin d)))) : FitsWindow B c b p r f g :=
    ⟨window_cost B low,few B hb⟩
  have h := hard g g (fit A (by simp)) (fit S (by simp))
  simp [live] at h

def PortResidual (C : PortCode X W) (A S : Finset (Fin d)) (c : Side)
    (b p r : ℕ) (F : Ports W d → K) : Prop :=
  ∀ (G : Ports W d → K), Readable c b (contrast C G) →
    ∃ B ∈ ({A,S} : Finset (Finset (Fin d))), ∃ T ⊆ B, B.card ≤ T.card+2*p ∧
      ∀ E : Finset (Ports W d), E.card ≤ Fintype.card X^(d+r) →
        ∃ z : Ports X d, Off z ∧ breaksAt z = T ∧ contrast C F z ≠ contrast C G z ∧
          (∀ U, encodedAt C z U ∉ E) ∧ ∃ U, Off (encodedAt C z U) ∧
            F (encodedAt C z U) ≠ G (encodedAt C z U)

theorem residual_port_test (C : PortCode X W)
    (hard : Incompatible A S c c b p r q (contrast C F)) :
    PortResidual C A S c b p r F := by
  intro G low
  obtain ⟨B,inB,T,inT,sz,many⟩ := hard.no_common low
  exact ⟨B,inB,T,inT,sz,fun E small => code_fresh C T E (small.trans_lt many)⟩

theorem PortResidual.no_representation [Fintype I] {C : PortCode X W}
    (hard : PortResidual C A S c b p r F) (low : Readable c b G)
    (f : I → Ports W d → K) (blind : ∀ i, ∃ j, ∀ z, f i (pin C.left C.right j z) = f i z)
    (E : Finset (Ports W d)) (small : E.card ≤ Fintype.card X^(d+r)) :
    ∃ z ∉ E, Off z ∧ F z ≠ G z + ∑ i, f i z := by
  have cheap : Readable c b (contrast C (G + fun z => ∑ i, f i z)) := by
    rw [contrast_add,blind_sum C f blind,add_zero]
    exact code_read C low
  obtain ⟨_,_,_,_,_,outside⟩ := hard _ cheap
  obtain ⟨z,_,_,_,clear,U,bad,ne⟩ := outside E small
  exact ⟨_,clear U,bad,ne⟩

def moveBand {w : ℕ} (k : ℕ) (_hk : k ≤ w) (x : Fin w) : Fin w :=
  if h : x.val+k < w then ⟨x.val+k,h⟩ else ⟨x.val+k-w,by omega⟩

theorem port_code_exists {n w : ℕ} (size : 3*n ≤ w) :
    Nonempty (PortCode (Fin n) (Fin w)) := by
  let plain : Fin n ↪ Fin w := Fin.castLEEmb (by omega)
  let step := fun (k : ℕ) (hk : k ≤ w) => (⟨moveBand k hk,by
    intro x y h
    have := congrArg Fin.val h
    apply Fin.ext
    unfold moveBand at this
    split_ifs at this <;> simp only at this <;> omega⟩ : Fin w ↪ Fin w)
  have a (x : Fin n) : (plain x).val = x.val := rfl
  have b (x : Fin n) : (step n (by omega) (plain x)).val = x.val+n := by
    change (moveBand n (by omega) (plain x)).val = _
    simp [moveBand,a,show x.val+n < w by omega]
  have e (x : Fin n) : (step (2*n) (by omega) (plain x)).val = x.val+2*n := by
    change (moveBand (2*n) (by omega) (plain x)).val = _
    simp [moveBand,a,show x.val+2*n < w by omega]
  refine ⟨⟨plain,step n (by omega),step (2*n) (by omega),?_,?_,?_⟩⟩
  all_goals
    intro x y eq
    have h := congrArg Fin.val eq
    simp only [b,e,a] at h
    omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
