module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Run one arithmetic expression on several inputs, recording all
first-order perturbations simultaneously. A constant profile (including
its perturbations) carries no information about the input index. -/

public noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.ProbeSpace
open Module Submodule TrivSqZeroExt
open scoped Classical

abbrev Jet (K J : Type) := TrivSqZeroExt K (J → K)

variable {K I J : Type} [Field K]

abbrev Profile (K I J : Type) := I → Jet K J

def value (x : Profile K I J) : I → K := fun i => (x i).fst

def column (x : Profile K I J) (j : J) : I → K := fun i => (x i).snd j

def space (x : Profile K I J) : Submodule K (I → K) :=
  span K (insert 1 (insert (value x) (Set.range (column x))))

theorem one_mem (x : Profile K I J) : (1 : I → K) ∈ space x :=
  subset_span (Set.mem_insert _ _)

theorem value_mem (x : Profile K I J) : value x ∈ space x :=
  subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem column_mem (x : Profile K I J) (j : J) : column x j ∈ space x :=
  subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j,rfl⟩))

theorem space_le {x : Profile K I J} {U : Submodule K (I → K)}
    (o : (1 : I → K) ∈ U) (v : value x ∈ U) (c : ∀ j, column x j ∈ U) :
    space x ≤ U := by
  apply span_le.mpr
  rintro _ (rfl | rfl | ⟨j,rfl⟩)
  · exact o
  · exact v
  · exact c j

def Flat (x : Profile K I J) : Prop := ∃ a, ∀ i, x i = a

theorem const_mem {U : Submodule K (I → K)} (o : (1 : I → K) ∈ U) (a : K) :
    (fun _ : I => a) ∈ U := by
  simpa [Pi.smul_def] using U.smul_mem a o

theorem Flat.le {x : Profile K I J} (h : Flat x) {U : Submodule K (I → K)}
    (o : (1 : I → K) ∈ U) : space x ≤ U := by
  obtain ⟨a,h⟩ := h
  apply space_le o
  · unfold value
    simpa only [h] using const_mem o a.fst
  · intro j
    unfold column
    simpa only [h] using const_mem o (a.snd j)

theorem flat_mul_le {x y : Profile K I J} (h : Flat x) : space (x*y) ≤ space y := by
  obtain ⟨a,h⟩ := h
  apply space_le (one_mem y)
  · unfold value
    simpa [value,h,Pi.smul_def] using (space y).smul_mem a.fst (value_mem y)
  · intro j
    have eq : column (x*y) j = a.fst • column y j + a.snd j • value y := by
      funext i
      simp [column,value,h,op_smul_eq_smul,mul_comm]
    rw [eq]
    exact (space y).add_mem ((space y).smul_mem _ (column_mem y j))
      ((space y).smul_mem _ (value_mem y))

def charge (x : Profile K I J) : ℕ :=
  if Flat x then 0 else finrank K (space x)

theorem Flat.free {x : Profile K I J} (h : Flat x) : charge x = 0 :=
  ite_eq_left h

theorem charge_eq {x : Profile K I J} (h : ¬Flat x) : charge x = finrank K (space x) :=
  ite_eq_right h

theorem charge_le (x : Profile K I J) : charge x ≤ finrank K (space x) := by
  unfold charge
  split <;> simp

variable [Fintype I]

private theorem combine {x y z : Profile K I J}
    (both : Flat x → Flat y → Flat z)
    (left : Flat x → space z ≤ space y) (right : Flat y → space z ≤ space x)
    (bound : finrank K (space z) ≤ finrank K (space x) + finrank K (space y)) :
    charge z ≤ charge x + charge y := by
  by_cases hx : Flat x
  · by_cases hy : Flat y
    · rw [(both hx hy).free]
      exact Nat.zero_le _
    rw [hx.free,zero_add,charge_eq hy]
    exact (charge_le z).trans (finrank_mono (left hx))
  by_cases hy : Flat y
  · rw [hy.free,add_zero,charge_eq hx]
    exact (charge_le z).trans (finrank_mono (right hy))
  rw [charge_eq hx,charge_eq hy]
  exact (charge_le z).trans bound

private theorem linear_gate {x y z : Profile K I J}
    (both : Flat x → Flat y → Flat z)
    (sub : space z ≤ space x ⊔ space y) : charge z ≤ charge x + charge y := by
  apply combine both
  · exact fun h => sub.trans (sup_le (h.le (one_mem y)) le_rfl)
  · exact fun h => sub.trans (sup_le le_rfl (h.le (one_mem x)))
  exact (finrank_mono sub).trans (by
    have := finrank_sup_add_finrank_inf_eq (space x) (space y)
    omega)

theorem charge_add (x y : Profile K I J) : charge (x+y) ≤ charge x + charge y := by
  apply linear_gate
  · rintro ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun i => by simp [ha,hb]⟩
  apply space_le (mem_sup_left (one_mem x))
  · exact Submodule.add_mem_sup (value_mem x) (value_mem y)
  · exact fun j => Submodule.add_mem_sup (column_mem x j) (column_mem y j)

theorem charge_sub (x y : Profile K I J) : charge (x-y) ≤ charge x + charge y := by
  apply linear_gate
  · rintro ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a-b,fun i => by simp [ha,hb]⟩
  apply space_le (mem_sup_left (one_mem x))
  · exact (space x ⊔ space y : Submodule K (I → K)).sub_mem
      (mem_sup_left (value_mem x)) (mem_sup_right (value_mem y))
  · exact fun j => (space x ⊔ space y : Submodule K (I → K)).sub_mem
      (mem_sup_left (column_mem x j)) (mem_sup_right (column_mem y j))

private theorem mul_dim [Nonempty I] (x y : Profile K I J) :
    finrank K (space (x*y)) ≤ finrank K (space x) + finrank K (space y) := by
  let D := ((LinearMap.mulLeft K (value y)).comp (space x).subtype).coprod
    ((LinearMap.mulLeft K (value x)).comp (space y).subtype)
  have applyD (u : space x) (v : space y) :
      D (u,v) = value y * u.val + value x * v.val := rfl
  have ker : ∃ w, D w = 0 ∧ w ≠ 0 := by
    by_cases hy : value y = 0
    · refine ⟨(⟨1,one_mem x⟩,0), ?_, ?_⟩
      · rw [applyD,hy]
        simp
      · exact fun h => one_ne_zero (congrArg (fun t : space x × space y => t.1.val) h)
    · refine ⟨(⟨value x,value_mem x⟩, -⟨value y,value_mem y⟩), ?_, ?_⟩
      · rw [applyD]
        simp [mul_comm]
      · intro h
        have z := congrArg (fun t : space x × space y => t.2.val) h
        exact hy (by simpa using z)
  obtain ⟨w,hw,ne⟩ := ker
  have pos : 1 ≤ finrank K (LinearMap.ker D) := by
    rw [← finrank_span_singleton (K := K) ne]
    exact finrank_mono ((span_singleton_le_iff_mem _ _).mpr hw)
  have inc : space (x*y) ≤ (K ∙ (1 : I → K)) ⊔ LinearMap.range D := by
    apply space_le (mem_sup_left (mem_span_singleton_self _))
    · apply mem_sup_right
      exact ⟨(0,⟨value y,value_mem y⟩),by rw [applyD]; simp; rfl⟩
    · intro j
      apply mem_sup_right
      refine ⟨(⟨column x j,column_mem x j⟩,⟨column y j,column_mem y j⟩),?_⟩
      rw [applyD]
      funext i
      simp [value,column,op_smul_eq_smul,add_comm]
  have dim := D.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at dim
  have sup := finrank_sup_add_finrank_inf_eq (K ∙ (1 : I → K)) (LinearMap.range D)
  rw [finrank_span_singleton (by exact one_ne_zero)] at sup
  exact (finrank_mono inc).trans (by omega)

theorem charge_mul [Nonempty I] (x y : Profile K I J) :
    charge (x*y) ≤ charge x + charge y := by
  apply combine _ flat_mul_le _ (mul_dim x y)
  · rintro ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b,fun i => by simp [ha,hb]⟩
  · intro h
    rw [mul_comm]
    exact flat_mul_le h

/-- A leaf whose perturbations do not depend on the probe costs at most two. -/
theorem scalar_leaf (x : Profile K I J) (fixed : ∃ v, ∀ i, (x i).snd = v) :
    charge x ≤ 2 := by
  obtain ⟨v,h⟩ := fixed
  let U := K ∙ (1 : I → K)
  let V := K ∙ value x
  have o : (1 : I → K) ∈ U ⊔ V := mem_sup_left (mem_span_singleton_self _)
  have inc : space x ≤ U ⊔ V := by
    apply space_le o (mem_sup_right (mem_span_singleton_self _))
    intro j
    unfold column
    simpa only [h] using const_mem o (v j)
  have dim (f : I → K) : finrank K (K ∙ f) ≤ 1 := by
    by_cases zero : f = 0
    · rw [span_singleton_eq_bot.mpr zero,finrank_bot]
      exact Nat.zero_le _
    · exact (finrank_span_singleton zero).le
  have a : finrank K U ≤ 1 := dim _
  have b : finrank K V ≤ 1 := dim _
  have := finrank_sup_add_finrank_inf_eq U V
  exact (charge_le x).trans ((finrank_mono inc).trans (by omega))

/-- Independent directions read at different probes fill the observation space. -/
theorem charge_diagonal [Nontrivial I] [DecidableEq I] (x : Profile K I I)
    (diag : ∀ i, (x i).snd = Pi.single i 1) :
    charge x = Fintype.card I := by
  have col (j : I) : column x j = Pi.basisFun K I j := by
    funext i
    by_cases e : i = j <;> simp [column,diag,Pi.basisFun_apply,e]
  have full : space x = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun K I).span_eq]
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [← col]
    exact column_mem x j
  have varies : ¬Flat x := by
    rintro ⟨a,h⟩
    obtain ⟨i,j,ne⟩ := exists_pair_ne I
    have eq : (x i).snd j = (x j).snd j := by rw [h,h]
    simp [diag,ne.symm] at eq
  rw [charge_eq varies,full,finrank_top,finrank_pi]

end DeltaCircuit.AlgebraicComplexity.Valiant.ProbeSpace
