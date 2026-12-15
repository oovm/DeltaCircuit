import DeltaCircuitAlgebraicComplexity.ValiantSweepPortInterpolation

/-! An endpoint may depend on every other port. Only its one-variable
slices have to lie in the stipulated subspace. A single simultaneous
projection removes all such terms and preserves the clean diagonal. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W X K I : Type} [Field K] [Fintype W] {d b : ℕ}
  {c : Side} {F : Ports W d → K} {P : Pin d → Interpolator W K}

def mate (i : Pin d) : Pin d := (i.1,!i.2)

def Clear (P : Pin d → Interpolator W K) (z : Ports W d) : Prop :=
  ∀ i, atPin i z ∉ (P (mate i)).piv

def sweepPins (P : Pin d → Interpolator W K) : List (Pin d) → (Ports W d → K) → Ports W d → K
  | [], f => f
  | i :: l, f => reducePin (P i) i (sweepPins P l f)

theorem sweepPins_read (P : Pin d → Interpolator W K) (l : List (Pin d))
    (low : Readable c b F) : Readable c b (sweepPins P l F) := by
  induction l with
  | nil => exact low
  | cons i l ih => exact reduce_read _ _ ih

theorem sweepPins_sum (P : Pin d → Interpolator W K) (l : List (Pin d))
    (f : I → Ports W d → K) (S : Finset I) (z : Ports W d) :
    sweepPins P l (subtotal f S) z = ∑ i ∈ S, sweepPins P l (f i) z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    have eq : sweepPins P l (subtotal f S) = subtotal (fun j => sweepPins P l (f j)) S :=
      funext ih
    simp only [sweepPins,eq,reduce_sum]

omit [Fintype W] in
theorem at_other {i j : Pin d} (ne : i ≠ j) (z : Ports W d) (x : W) :
    atPin i (putPin j x z) = atPin i z := by
  obtain ⟨i,t⟩ := i
  cases t <;> simp [atPin,putPin,pin,ne]

theorem sweepPins_comm (l : List (Pin d)) (i : Pin d) (hi : i ∉ l) (F : Ports W d → K) :
    reducePin (P i) i (sweepPins P l F) = sweepPins P l (reducePin (P i) i F) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have h := not_or.mp (mt List.mem_cons.mpr hi)
    rw [sweepPins,sweepPins,reduce_comm _ _ h.1,ih h.2]

theorem sweepPins_fixed (P : Pin d → Interpolator W K) (l : List (Pin d)) (i : Pin d)
    (out : i ∉ l) (zero : ∀ z, atPin i z ∉ (P (mate i)).piv → F z = 0)
    (z : Ports W d) (hz : atPin i z ∉ (P (mate i)).piv) : sweepPins P l F z = 0 := by
  induction l generalizing z with
  | nil => exact zero z hz
  | cons j l ih =>
    have h := not_or.mp (mt List.mem_cons.mpr out)
    rw [sweepPins,reducePin,ih h.2 z hz,sum_eq_zero,sub_zero]
    intro x _
    rw [ih h.2 _ (by rw [at_other h.1]; exact hz),mul_zero]

def InSlice (U : Pin d → Submodule K (W → K)) (F : Ports W d → K) : Prop :=
  ∃ i, ∀ z, (fun x => F (putPin i x z)) ∈ U i

def Restores (P : Pin d → Interpolator W K) (U : Pin d → Submodule K (W → K)) : Prop :=
  ∀ i, ∀ f ∈ U i, ∀ x ∉ (P (mate i)).piv, ∑ y, (P i).weight x y * f y = f x

theorem sweepPins_vanish {U : Pin d → Submodule K (W → K)} (good : Restores P U)
    (slice : InSlice U F) (z : Ports W d) (hz : Clear P z) :
    sweepPins P (allPins d) F z = 0 := by
  obtain ⟨i,h⟩ := slice
  have zero (t : Ports W d) (ht : atPin i t ∉ (P (mate i)).piv) : reducePin (P i) i F t = 0 := by
    have eq := good i _ (h t) (atPin i t) ht
    have back : putPin i (atPin i t) t = t := by
      obtain ⟨j,b⟩ := i
      cases b <;> apply Prod.ext <;> funext k <;> by_cases hk : k = j <;> simp [putPin,pin,atPin,hk]
    rw [back] at eq
    exact sub_eq_zero.mpr eq.symm
  have aux (l : List (Pin d)) (nd : l.Nodup) (hi : i ∈ l) (y : Ports W d)
      (hy : atPin i y ∉ (P (mate i)).piv) : sweepPins P l F y = 0 := by
    induction l generalizing y with
    | nil => simp at hi
    | cons j l ih =>
      obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
      rcases List.mem_cons.mp hi with eq | mem
      · subst j
        rw [sweepPins,sweepPins_comm _ _ out]
        exact sweepPins_fixed P l i out zero y hy
      have ne : i ≠ j := fun e => out (e ▸ mem)
      rw [sweepPins,reducePin,ih rest mem y hy,sum_eq_zero,sub_zero]
      intro x _
      rw [ih rest mem _ (by rw [at_other ne]; exact hy),mul_zero]
  exact aux _ (Finset.nodup_toList _) (by simp) z (hz i)

def ApartPins (P : Pin d → Interpolator W K) :=
  ∀ i, Disjoint (P i).piv (P (mate i)).piv

theorem sweepPins_diag (apart : ApartPins P) (quiet : ∀ z, Off z → F z = 0)
    (l : List (Pin d)) (z : Ports W d) (hz : Clear P z) : sweepPins P l F z = F z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    rw [sweepPins,reducePin,ih z hz,sum_eq_zero,sub_zero]
    intro x _
    by_cases mem : x ∈ (P i).piv
    · have clear : Clear P (putPin i x z) := by
        intro j
        by_cases eq : j = i
        · subst j
          have self : atPin i (putPin i x z) = x := by
            obtain ⟨k,t⟩ := i
            cases t <;> simp [atPin,putPin,pin]
          rw [self]
          exact disjoint_left.mp (apart i) mem
        rw [at_other eq]; exact hz j
      have off : Off (putPin i x z) := by
        intro same
        have out := hz (mate i)
        obtain ⟨k,t⟩ := i
        have e := congrFun same k
        cases t <;> simp [putPin,pin,mate,atPin] at e out <;> grind
      rw [ih _ clear,quiet _ off,mul_zero]
    · rw [(P i).support _ _ mem,zero_mul]

variable [Fintype X]

theorem plan_exists (U : Pin d → Submodule K (W → K))
    (room : ∀ i, Fintype.card X + (Module.finrank K (U (i,false)) +
      Module.finrank K (U (i,true))) ≤ Fintype.card W) :
    ∃ (P : Pin d → Interpolator W K) (e : Fin d → X ↪ W), ApartPins P ∧ Restores P U ∧
      ∀ z : Ports X d, Clear P (fun i => e i (z.1 i),fun i => e i (z.2 i)) := by
  choose L R dis nl nr hl hr using fun i => pivot_pair (U (i,false)) (U (i,true))
  let P := fun j : Pin d => if j.2 then R j.1 else L j.1
  have chooseState (i : Fin d) : ∃ e : X ↪ W, ∀ x, e x ∉ (L i).piv ∪ (R i).piv := by
    let S := (L i).piv ∪ (R i).piv
    have le : Fintype.card X ≤ Fintype.card {x : W // x ∉ S} := by
      rw [Fintype.card_subtype_compl,Fintype.card_coe]
      have h := ((card_union_le _ _).trans (Nat.add_le_add (nl i) (nr i)))
      have big := room i
      unfold S
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
    exact ⟨⟨fun x => (e x).val,fun _ _ h => e.injective (Subtype.ext h)⟩,fun x => (e x).property⟩
  choose e he using chooseState
  refine ⟨P,e,?_,?_,?_⟩
  · rintro ⟨i,t⟩
    cases t
    · exact dis i
    · exact (dis i).symm
  · rintro ⟨i,t⟩ f hf x hx
    cases t
    · exact hl i f hf x
    · exact hr i f hf x hx
  · rintro z ⟨i,t⟩
    cases t
    · exact fun h => he i (z.1 i) (mem_union_right _ h)
    · exact fun h => he i (z.2 i) (mem_union_left _ h)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
