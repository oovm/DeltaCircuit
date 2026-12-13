module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Defs

/-! Joint responses of finitely many branches. All tests share an observation
index, but each branch may choose a different linear functional. -/

@[expose] public noncomputable section
namespace DeltaCircuit.JointResponse
variable {K I V B : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype I] [DecidableEq I] {F : B → I → V} {x : V} {y : B → K} {j : I}

def Reads (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (F : B → I → V) (x : V) (j : I) : Prop :=
  Pi.single j x ∈ Submodule.span K (Set.range F)

theorem delete_of_not_reads (total : ∀ b, ∑ i, F b i = y b • x) (out : ¬ Reads K F x j) :
    ∃ v : I → Module.Dual K V, v j = 0 ∧ ∀ b, ∑ i, v i (F b i) = y b := by
  unfold Reads at out
  obtain ⟨u,ne,kill⟩ := Submodule.exists_le_ker_of_notMem out
  let w : Module.Dual K (I → V) := (u (Pi.single j x))⁻¹ • u
  let e (i : I) : V →ₗ[K] (I → V) :=
    LinearMap.single K (fun _ => V) i
  have one : w (e j x) = 1 := by
    change (u (Pi.single j x))⁻¹ * u (Pi.single j x) = 1
    exact inv_mul_cancel₀ ne
  refine ⟨fun i => w.comp (e j - e i),by simp,?_⟩
  intro b
  have zero : w (F b) = 0 := by
    have eq : u (F b) = 0 :=
      LinearMap.mem_ker.mp (kill (Submodule.subset_span (Set.mem_range_self b)))
    simp [w,eq]
  have diag : (∑ i, e i (F b i)) = F b := by
    funext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i (F b)
  change (∑ i, w (e j (F b i) - e i (F b i))) = _
  rw [← map_sum,Finset.sum_sub_distrib,diag,← map_sum,total,map_sub,zero,
    sub_zero,map_smul,map_smul,one,smul_eq_mul,mul_one]

theorem Reads.forced (h : Reads K F x j) (total : ∀ b, ∑ i, F b i = y b • x)
    (v : I → Module.Dual K V) (same : ∀ b, ∑ i, v i (F b i) = y b) (ne : x ≠ 0) :
    v j x = 1 := by
  have valid (a : I → V) (mem : a ∈ Submodule.span K (Set.range F)) :
      (∑ i, v i (a i)) • x = ∑ i, a i := by
    induction mem using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b,rfl⟩ := hz
      rw [same,total]
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [Pi.add_apply,map_add,Finset.sum_add_distrib,add_smul,ha,hb]
    | smul c a _ ha =>
      simp only [Pi.smul_apply,map_smul,← Finset.smul_sum,smul_assoc,ha]
  have eq := valid _ h
  have h' : v j x • x = x := by simpa [Pi.single_apply,apply_ite] using eq
  exact (smul_left_injective K ne) (h'.trans (one_smul K x).symm)

theorem reads_iff_no_deletion (total : ∀ b, ∑ i, F b i = y b • x) (ne : x ≠ 0) :
    Reads K F x j ↔ ¬ ∃ v : I → Module.Dual K V,
      v j = 0 ∧ ∀ b, ∑ i, v i (F b i) = y b := by
  constructor
  · rintro h ⟨v,z,same⟩
    have one := h.forced total v same ne
    simp [z] at one
  · exact fun h => by_contra fun bad => h (delete_of_not_reads total bad)

end DeltaCircuit.JointResponse
