import DeltaCircuitAlgebraicComplexity.ValiantProfileSpine
import DeltaCircuitAlgebraicComplexity.ValiantChainObstruction

/-! Fix a list of partitions from the budget and the slots alone. Each
formula then provides a single list of products, valid at every coefficient
address with distinct variables. Different partitions may cancel. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial Mixed Mixed.Profile

namespace Mixed.Profile

variable {I σ K : Type} [Field K]

structure Plan (I : Type) where
  blocks : List (List I)
  bits : ℕ

def Plan.Legal (l : List I) (h : ℕ) (p : Plan I) : Prop :=
  p.blocks.flatten.Perm l ∧ (∀ a ∈ p.blocks, a ≠ []) ∧
  2*l.length ≤ 2^p.blocks.length ∧ p.bits + p.blocks.length ≤ h+1

def plan (s : Profile I) : Plan I :=
  ⟨(long_spine s).choose,(long_spine s).choose_spec.choose⟩

theorem plan_spec (s : Profile I) :
    Spine s (plan s).blocks (plan s).bits ∧ 2*s.leaves ≤ 2^(plan s).blocks.length :=
  (long_spine s).choose_spec.choose_spec

def plans (l : List I) (t : ℕ) := (shapes (4*t+1) l).map plan

theorem plans_valid (l : List I) (t : ℕ) :
    (plans l t).length ≤ Chain.groupBound l.length t ∧
      ∀ p ∈ plans l t, p.Legal l (4*t+1) := by
  refine ⟨by rw [plans,List.length_map]; exact shape_count (4*t+1) l,?_⟩
  intro p hp
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
  obtain ⟨r,long⟩ := plan_spec s
  obtain ⟨cnt,dep,_⟩ := shape_budget _ _ _ hs
  rw [cnt] at long
  exact ⟨r.order.trans (slots_perm _ _ _ hs),r.nonempty,long,
    r.price.trans (Nat.add_le_add_right dep 1)⟩

def Supplies (l : List I) (t : ℕ) (f : (I → σ) → K) : Prop :=
  ∃ terms : ∀ s : Profile I, Fin (2^(plan s).bits) → (I → σ) → K,
    (∀ s i, Factored (plan s).blocks (terms s i)) ∧
    ∀ x, (l.map x).Nodup → f x =
      ((shapes (4*t+1) l).map fun s => ∑ i, terms s i x).sum

theorem supplies {p : MvPolynomial σ K} {t : ℕ} (small : Formula p (2^t))
    (l : List I) (pos : 0 < l.length) :
    Supplies l t (fun x => p.coeff (powers (l.map x))) := by
  have get (s : Profile I) : ∃ f : Decoder σ K s, s ∈ shapes (4*t+1) l →
      ∀ x, contract x s f = packet x s (4*t+1) p := by
    by_cases h : s ∈ shapes (4*t+1) l
    · obtain ⟨f,eq⟩ := packet_local s _ p (small.balance le_rfl)
        (shape_budget _ _ _ h).2.1 1
      exact ⟨f,fun _ x => (eq x).trans (one_mul _)⟩
    exact ⟨silent _,fun m => (h m).elim⟩
  choose f eq using get
  have prod (s : Profile I) := (plan_spec s).1.products (f s)
  unfold Products at prod
  choose terms ok sum using prod
  refine ⟨terms,ok,fun x distinct => ((formula_table small le_rfl l pos).1 x distinct).trans ?_⟩
  exact congrArg List.sum (List.map_congr_left fun s hs =>
    (eq s hs x).symm.trans (sum s x))

end Mixed.Profile

namespace Chain

variable {K I Q : Type} [Field K]

def ByProducts (K : Type) [Field K] (l : List I) (a b : Q) (t : ℕ) : Prop :=
  ∃ terms : ∀ s : Profile I, Fin (2^(plan s).bits) → (I → Var I Q) → K,
    (∀ s i, Factored (plan s).blocks (terms s i)) ∧
    ∀ e, target K l a b e =
      ((shapes (4*t+1) l).map fun s => ∑ i, terms s i (pick e)).sum

theorem products_of_formula [Fintype Q] [DecidableEq Q] {l : List I} (nd : l.Nodup)
    (pos : 0 < l.length) {a b : Q} {t : ℕ} (small : Formula (entry K l a b) (2^t)) :
    ByProducts K l a b t := by
  obtain ⟨terms,ok,eq⟩ := supplies small l pos
  exact ⟨terms,ok,fun e => (coefficient K l nd a b e).symm.trans
    (eq (pick e) (pick_nodup l nd e))⟩

theorem separation_of_products (K : Type) [Field K]
    (hard : ∀ A k : ℕ, ∃ (d q t : ℕ) (a b : Fin q),
      0 < d ∧ A * (sizeIndex (List.range d) (Fin q) + 1)^k ≤ 2^t ∧
      ¬ ByProducts K (List.range d) a b t) :
    VF K ⊂ VBP K := by
  apply (Path.separation_iff K).mpr
  rintro ⟨_,A,k,small⟩
  obtain ⟨d,q,t,a,b,pos,le,no⟩ := hard A k
  obtain ⟨_,tr,cost⟩ := Path.project_formula (branch K (List.range d) a b) (small _)
  exact no (products_of_formula List.nodup_range (by simpa using pos) ⟨_,tr,cost.trans le⟩)

end Chain
end DeltaCircuit.AlgebraicComplexity.Valiant
