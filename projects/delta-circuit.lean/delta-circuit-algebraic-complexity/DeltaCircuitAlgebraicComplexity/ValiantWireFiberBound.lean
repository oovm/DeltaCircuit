import DeltaCircuitAlgebraicComplexity.ValiantWireFiberProduct

/-! A single pinned test preserves each native cut. No dimension of the
slice space enters the resulting product-count lower bound. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

theorem Least.fiber_sum (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty)
    (J : Set E) (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i))
    (p : Ends E Bool) (cover : ∀ i ∉ S, coversPin p (a i) (side i))
    (pin : ∀ i ∈ S, ∃ b, held J p (a i) b) :
    ∃ L R : I → Table E K w, ∀ s, onBlock K J s = ∑ i ∈ S, piece (a i) o (L i) (R i) s := by
  obtain ⟨x,φ,norm,kill⟩ := h.fiber_test S ne p side cover
  let P := fiberMap J p o x φ
  let F := fun i => piece (a i) o (u i) (v i)
  have total : onBlock K J = P (portion S o a u v) := by
    funext s
    have e := kill _ (h.install_gap S J side locality s)
    rw [map_sub,map_smul,map_sub,map_smul,norm,smul_eq_mul,mul_one,sub_eq_zero] at e
    exact e
  have one (i : I) : ∃ l r, i ∈ S → P (F i) = piece (a i) o l r := by
    by_cases hi : i ∈ S
    · obtain ⟨b,ok⟩ := pin i hi
      obtain ⟨l,r,e⟩ := fiber_product (o := o) J p (a i) b ok x φ (u i) (v i)
      exact ⟨l,r,fun _ => e⟩
    · exact ⟨0,0,fun hi' => (hi hi').elim⟩
  choose L R eq using one
  refine ⟨L,R,fun s => ?_⟩
  have out : onBlock K J = ∑ i ∈ S, piece (a i) o (L i) (R i) := by
    rw [total,portion,map_sum]
    exact sum_congr rfl eq
  simpa only [Finset.sum_apply] using congrFun out s

theorem Least.fiber_projection (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty)
    (J : Finset E) (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i))
    (p : Ends E Bool) (cover : ∀ i ∉ S, coversPin p (a i) (side i))
    (pin : ∀ i ∈ S, ∃ b, held J p (a i) b) (rev : I → Bool) :
    w ^ J.card ≤ ∑ i ∈ S, w ^ leaks J (a i) (rev i) := by
  obtain ⟨L,R,eq⟩ := h.fiber_sum S ne J side locality p cover pin
  let X := ↥J → Fin w
  let A := fun i (x y : X) => piece (a i) o (L i) (R i) (query J o.1 x y)
  have bound := (Chain.Live.separated_batch (F := A) (r := fun i => w ^ leaks J (a i) (rev i))
    S (fun i _ => (query_charge J o (a i) (rev i)).separated (L i) (R i))).rank_le
  have id : Matrix.of (fun x y => ∑ i ∈ S, A i x y) = (1 : Matrix X X K) := by
    ext x y
    rw [Matrix.of_apply,Matrix.one_apply]
    refine (eq (query J o.1 x y)).symm.trans ?_
    rw [query_block]
  rw [id,Matrix.rank_one] at bound
  simpa only [X,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] using bound

theorem Least.fiber_count (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty)
    (J : Finset E) (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i))
    (p : Ends E Bool) (cover : ∀ i ∉ S, coversPin p (a i) (side i))
    (pin : ∀ i ∈ S, ∃ b, held J p (a i) b)
    (rev : I → Bool) (aligned : ∀ i ∈ S, leaks J (a i) (rev i) = 0) :
    w ^ J.card ≤ S.card := by
  refine (h.fiber_projection S ne J side locality p cover pin rev).trans_eq ?_
  calc
    _ = ∑ _i ∈ S, 1 := sum_congr rfl (fun i hi => by rw [aligned i hi,pow_zero])
    _ = _ := by simp

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
