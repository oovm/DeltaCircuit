import DeltaCircuitAlgebraicComplexity.ValiantWireSliceBalance

/-! A private test can be concentrated on one assignment of endpoints
read by every free outside partner. The assignment is chosen once. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

/-- The false endpoints of p are fixed. The selected factor of c
must see them all; it may also see other endpoints. -/
def coversPin (p c : Ends E Bool) (b : Bool) : Prop :=
  (∀ e, p.1 e = false → c.1 e = !b) ∧ (∀ e, p.2 e = false → c.2 e = !b)

def restrictFiber (p : Ends E Bool) (o x : Input E w) :
    Table E K w →ₗ[K] Table E K w where
  toFun F z := if splice p z o = x then F z else 0
  map_add' F G := by funext z; split <;> simp_all
  map_smul' d F := by funext z; split <;> simp_all

theorem mask_partner (p c : Ends E Bool) (x : Input E w) (b : Bool)
    (cover : coversPin p c b) (u v f : Table E K w) :
    restrictFiber p o x (replace c o u v b f) =
    replace c o u v b (restrictFiber p o x f) := by
  funext z
  have see : splice p (if b then splice c z o else splice c o z) o = splice p z o := by
    apply Prod.ext <;> funext e
    · cases h : p.1 e
      · cases b <;> simp [splice,h,cover.1 e h]
      · simp [splice,h]
    · cases h : p.2 e
      · cases b <;> simp [splice,h,cover.2 e h]
      · simp [splice,h]
  cases b <;> simp at see <;> simp [restrictFiber,replace,piece,see,ite_mul,mul_ite]

theorem restrict_outside (S : Finset I) (p : Ends E Bool) (side : I → Bool)
    (cover : ∀ i ∉ S, coversPin p (a i) (side i)) (x : Input E w)
    {G : Table E K w} (mem : G ∈ outside S o a u v side) :
    restrictFiber p o x G ∈ outside S o a u v side := by
  obtain ⟨f,rfl⟩ := mem
  refine ⟨fun i => restrictFiber p o x (f i),?_⟩
  change _ = restrictFiber p o x (∑ i ∈ univ \ S, replace (a i) o (u i) (v i) (side i) (f i))
  rw [map_sum]
  apply sum_congr rfl
  intro i hi
  exact (mask_partner p _ x _ (cover i (mem_sdiff.mp hi).2) _ _ _).symm

theorem Least.fiber_test (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty)
    (p : Ends E Bool) (side : I → Bool) (cover : ∀ i ∉ S, coversPin p (a i) (side i)) :
    ∃ (x : Input E w) (φ : Table E K w →ₗ[K] K),
      φ (restrictFiber p o x (agree K)) = 1 ∧
      ∀ G ∈ outside S o a u v side, φ (restrictFiber p o x G) = 0 := by
  obtain ⟨ψ,norm,kill,_⟩ := h.block_readout S ne ∅ side
    (fun _ _ e he => False.elim he)
  have split : ∑ x, restrictFiber p o x (agree K) = agree K := by
    funext z
    simp [Finset.sum_apply,restrictFiber]
  have hit : ∃ x, ψ (restrictFiber p o x (agree K)) ≠ 0 := by
    by_contra! zero
    have bad := congrArg ψ split
    rw [map_sum,sum_eq_zero (fun i _ => zero i),norm] at bad
    exact zero_ne_one bad
  obtain ⟨x,nz⟩ := hit
  refine ⟨x,(ψ (restrictFiber p o x (agree K)))⁻¹ • ψ,inv_mul_cancel₀ nz,fun G mem => ?_⟩
  have z := LinearMap.mem_ker.mp (kill (restrict_outside S p side cover x mem))
  simp [z]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
