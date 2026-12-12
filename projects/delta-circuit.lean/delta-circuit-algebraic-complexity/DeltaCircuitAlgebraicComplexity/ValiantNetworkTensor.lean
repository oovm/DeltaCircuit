import DeltaCircuitAlgebraicComplexity.ValiantTerminalTag

/-! A family of basis words represents their sum, with multiplicities.
Independent families give tensor products grouped at each site. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network

abbrev Tensor (I A K : Type) := (I → A) → K
abbrev Words (I A : Type) := A → I → A

variable {I A B J K : Type} [Field K]

open scoped Classical in
def array (K : Type) [Field K] [Fintype A] (w : Words I A) : Tensor I A K :=
  fun x => ∑ a, if w a = x then 1 else 0

def pair (u : Words I A) (v : Words I B) : Words I (A × B) :=
  fun r i => (u r.1 i, v r.2 i)

def tensor (f : Tensor I A K) (g : Tensor I B K) : Tensor I (A × B) K :=
  fun x => f (fun i => (x i).1) * g (fun i => (x i).2)

def pack (w : J → Words I A) : Words I (J → A) :=
  fun r i j => w j (r j) i

def bundle [Fintype J] (f : J → Tensor I A K) : Tensor I (J → A) K :=
  fun x => ∏ j, f j (fun i => x i j)

variable [Fintype A]

theorem array_pair [Fintype B] (u : Words I A) (v : Words I B) :
    array K (pair u v) = tensor (array K u) (array K v) := by
  classical
  funext x
  unfold tensor array
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have eq : pair u v (a,b) = x ↔
      u a = (fun i => (x i).1) ∧ v b = (fun i => (x i).2) := by
    simp only [pair, funext_iff, Prod.ext_iff, forall_and]
  by_cases h : u a = (fun i => (x i).1) <;> simp [eq, h]

theorem array_pack [Fintype J] [DecidableEq J] (w : J → Words I A) :
    array K (pack w) = bundle (fun j => array K (w j)) := by
  classical
  funext x
  unfold bundle array
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have eq : pack w r = x ↔ ∀ j, w j (r j) = fun i => x i j := by
    simp only [pack, funext_iff]
    exact forall_comm
  rw [Fintype.prod_ite_zero]
  simp [eq]

variable [Fintype I] [DecidableEq I]

def action (f : Tensor I A K) (L : I → A → B → K) : Tensor I B K :=
  fun y => ∑ x, f x * ∏ i, L i (x i) (y i)

def Restricts (f : Tensor I A K) (g : Tensor I B K) : Prop :=
  ∃ L : I → A → B → K, action f L = g

theorem action_array (w : Words I A) (L : I → A → B → K) (y : I → B) :
    action (array K w) L y = ∑ a, ∏ i, L i (w a i) (y i) := by
  classical
  unfold action array
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul]

theorem restricts_iff {d : ℕ} (f : Terminal.Table d A K) (g : Terminal.Table d B K) :
    Restricts f g ↔ Terminal.LocalImage f g := by
  constructor
  · rintro ⟨L, rfl⟩
    exact ⟨L, fun _ => rfl⟩
  · rintro ⟨L, h⟩
    exact ⟨L, funext fun y => (h y).symm⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
