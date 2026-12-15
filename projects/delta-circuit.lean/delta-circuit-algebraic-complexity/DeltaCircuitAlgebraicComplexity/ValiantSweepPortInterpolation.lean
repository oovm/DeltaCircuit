import DeltaCircuitAlgebraicComplexity.ValiantSweepPortPivot

/-! Interpolate on disjoint pivot sets and retain every other state.
Each subtraction acts on just one endpoint, even when its coefficients
depend on the value at that endpoint. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W K I : Type} [Field K] [Fintype W] {d b : ℕ} {c : Side}
  {F : Ports W d → K}

structure Interpolator (W K : Type) [Field K] where
  piv : Finset W
  weight : W → W → K
  support : ∀ x i, i ∉ piv → weight x i = 0

def Interpolator.Reproduces (P : Interpolator W K) (U : Submodule K (W → K)) :=
  ∀ f ∈ U, ∀ x, ∑ i, P.weight x i * f i = f x

theorem pivot_pair (U V : Submodule K (W → K)) :
    ∃ L R : Interpolator W K, Disjoint L.piv R.piv ∧
      L.piv.card ≤ Module.finrank K U ∧ R.piv.card ≤ Module.finrank K V ∧
      L.Reproduces U ∧ (∀ f ∈ V, ∀ x ∉ L.piv, ∑ i, R.weight x i * f i = f x) := by
  let vec := fun (S : Submodule K (W → K)) j => (Module.finBasis K S j).val
  obtain ⟨A,_,na,left⟩ := select_pins (vec U) univ
  obtain ⟨B,sub,nb,right⟩ := select_pins (vec V) (univ \ A)
  choose l ls lp using fun x => left x (mem_univ _)
  have pick (x : W) : ∃ h : W → K, (∀ i ∉ B, h i = 0) ∧
      (x ∉ A → ∀ j, ∑ i, h i * vec V j i = vec V j x) := by
    by_cases hx : x ∈ A
    · exact ⟨0,fun _ _ => rfl,fun out => (out hx).elim⟩
    obtain ⟨h,s,p⟩ := right x (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
    exact ⟨h,s,fun _ => p⟩
  choose r rs rp using pick
  have extend (S : Submodule K (W → K)) (z : W → K) (x : W)
      (good : ∀ a, ∑ i, z i * vec S a i = vec S a x) (f : W → K) (hf : f ∈ S) :
      ∑ i, z i * f i = f x := by
    let D : (W → K) →ₗ[K] K := ∑ i, z i • (LinearMap.proj i : (W → K) →ₗ[K] K)
    have val (j) : D (vec S j) = vec S j x := by simpa [D,LinearMap.sum_apply] using good j
    let base := Module.finBasis K S
    have repr : ∑ j, base.repr ⟨f,hf⟩ j • vec S j = f := by
      simpa only [map_sum,map_smul,Submodule.subtype_apply,vec,base] using
        congrArg S.subtype (base.sum_repr (⟨f,hf⟩ : S))
    have eq : D f = f x := by
      rw [← repr,map_sum]
      simp only [map_smul,val,Finset.sum_apply,Pi.smul_apply]
    simpa [D,LinearMap.sum_apply] using eq
  exact ⟨⟨A,l,ls⟩,⟨B,r,rs⟩,disjoint_left.mpr (fun _ h k => (mem_sdiff.mp (sub k)).2 h),
    by simpa using na,by simpa using nb,fun f hf x => extend U _ x (lp x) f hf,
    fun f hf x hx => extend V _ x (rp x hx) f hf⟩

def atPin (i : Pin d) (z : Ports W d) := if i.2 then z.2 i.1 else z.1 i.1

def putPin (i : Pin d) (x : W) := pin (fun _ => x) (fun _ => x) i

def reducePin (P : Interpolator W K) (i : Pin d) (F : Ports W d → K) (z : Ports W d) :=
  F z - ∑ x, P.weight (atPin i z) x * F (putPin i x z)

theorem reduce_read (P : Interpolator W K) (i : Pin d) (low : Readable c b F) :
    Readable c b (reducePin P i F) := by
  obtain ⟨n,le,J,inst,l,r,sz,eq⟩ := low
  change ∀ x y, F (join c x y) = ∑ j, l j x * r j y at eq
  have side (x y : Ports W d) : atPin i (join c x y) =
      if c (i.1.val+i.2.toNat) then atPin i y else atPin i x := by
    obtain ⟨i,t⟩ := i
    cases t <;> simp [atPin,join]
  let sub := fun (v : J → Ports W d → K) j z =>
    v j z - ∑ x, P.weight (atPin i z) x * v j (putPin i x z)
  refine ⟨n,le,?_⟩
  by_cases h : c (i.1.val+i.2.toNat) = true
  · refine ⟨J,inst,l,sub r,sz,fun x y => ?_⟩
    simp only [cutTable,reducePin,side,putPin,pin_join,ite_eq_left h,eq,sub,mul_sub,
      sum_sub_distrib,mul_sum]
    rw [sum_comm (s := (univ : Finset W))]
    congr 1
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro a _
    ring
  · refine ⟨J,inst,sub l,r,sz,fun x y => ?_⟩
    simp only [cutTable,reducePin,side,putPin,pin_join,ite_eq_right h,eq,sub,sub_mul,
      sum_sub_distrib,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm (s := (univ : Finset W))]

theorem reduce_sum (P : Interpolator W K) (i : Pin d) (f : I → Ports W d → K)
    (S : Finset I) (z : Ports W d) :
    reducePin P i (subtotal f S) z = ∑ j ∈ S, reducePin P i (f j) z := by
  simp only [reducePin,subtotal,mul_sum,sum_sub_distrib]
  rw [sum_comm (s := (univ : Finset W))]

theorem reduce_kill (P : Interpolator W K) (i : Pin d) (U : Submodule K (W → K))
    (good : P.Reproduces U) (slice : ∀ z, (fun x => F (putPin i x z)) ∈ U) :
    reducePin P i F = 0 := by
  funext z
  have back : putPin i (atPin i z) z = z := by
    obtain ⟨i,t⟩ := i
    cases t <;> apply Prod.ext <;> funext j <;> by_cases h : j = i <;>
      simp [putPin,pin,atPin,h]
  have eq := good _ (slice z) (atPin i z)
  rw [back] at eq
  exact sub_eq_zero.mpr eq.symm

theorem reduce_comm (P Q : Interpolator W K) {i j : Pin d} (ne : i ≠ j) (F : Ports W d → K) :
    reducePin P i (reducePin Q j F) = reducePin Q j (reducePin P i F) := by
  have fixed {i j : Pin d} (h : i ≠ j) (z : Ports W d) (x : W) :
      atPin i (putPin j x z) = atPin i z := by
    obtain ⟨i,t⟩ := i
    cases t <;> simp [atPin,putPin,pin,h]
  have swap (x y : W) (z : Ports W d) :
      putPin i x (putPin j y z) = putPin j y (putPin i x z) := by
    apply Prod.ext <;> funext k <;> simp only [putPin,pin] <;> split_ifs <;> grind
  funext z
  simp only [reducePin,fixed ne,fixed ne.symm,mul_sub,mul_sum,sum_sub_distrib]
  have eq : (∑ x, ∑ y, P.weight (atPin i z) x *
      (Q.weight (atPin j z) y * F (putPin j y (putPin i x z)))) =
      ∑ y, ∑ x, Q.weight (atPin j z) y *
      (P.weight (atPin i z) x * F (putPin i x (putPin j y z))) := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [swap,mul_left_comm]
  rw [eq]
  ring

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
