import DeltaCircuitAlgebraicComplexity.ValiantBranchTreeRead

/-! A local assignment leaves exactly one state monomial precisely when all wires agree. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Fork Finset MvPolynomial
open scoped Classical

variable {Q K V : Type} [Field K] [Fintype Q]

def tags (K : Type) [Field K] (t : Shape) (f : Vertex t → V) : MvPolynomial V K :=
  ∏ i, X (f i)

theorem tags_node {l r : Shape} (f : Vertex (.node l r) → V) :
    tags K (.node l r) f = tags K l (f ∘ west r) * tags K r (f ∘ east l) *
      X (f (top (.node l r))) := by
  unfold tags
  change (∏ i : Unit ⊕ (Vertex l ⊕ Vertex r), X (f i)) = _
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_unique,mul_comm]
  rfl

theorem tagged_state (t : Shape) (a b : Q) (z : Ends (Edge t) Q) (f : Vertex t → V) :
    state t (fun j => C (weight K t b z j) * X (f (owner t j))) a =
      if a = b ∧ z.1 = z.2 then tags K t f else 0 := by
  induction t generalizing a b with
  | tip =>
    have hz : z.1 = z.2 := funext fun i => Empty.elim i
    have tag : tags K .tip f = X (f ()) := by
      change (∏ i : Unit, (X (f i) : MvPolynomial V K)) = _
      rw [Fintype.prod_unique]
    by_cases h : a = b <;> simp [state,weight,owner,matchBit,h,hz,tag] <;> first | assumption | exact fun h => (h rfl).elim
  | node l r hl hr =>
    rw [state,join,sum_eq_single (z.1 (headL l r),z.1 (headR l r))]
    · have left := hl (z.1 (headL l r)) (z.2 (headL l r)) (subL z) (f ∘ west r)
      have right := hr (z.1 (headR l r)) (z.2 (headR l r)) (subR z) (f ∘ east l)
      refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) left right)
        (show C (matchBit K (a,z.1 (headL l r),z.1 (headR l r))
          (b,z.1 (headL l r),z.1 (headR l r))) * X (f (top (.node l r))) = _ from rfl)).trans ?_
      simp only [ends_node,tags_node]
      simp only [matchBit,Prod.mk.injEq,and_true,apply_ite C,map_one,map_zero]
      split_ifs <;> simp only [zero_mul,mul_zero,one_mul] <;> tauto
    · intro p _ hp
      have h : (a,p) ≠ (b,z.1 (headL l r),z.1 (headR l r)) :=
        fun e => hp (congrArg Prod.snd e)
      simp only [weight,Sum.elim_inl,matchBit,ite_eq_right h,map_zero,zero_mul,mul_zero]
    · simp

theorem probe_tree (t : Shape) (a : Q) (z : Ends (Edge t) Q) :
    probe (owner t) univ (state t X a) (weight K t a z) = agree K z := by
  unfold probe agree
  rw [Fork.project]
  simp only [bind₁_X_right]
  have e := tagged_state (K := K) t a a z id
  simp only [id_eq] at e
  rw [e]
  have tag : tags K t id = monomial (mark univ) (1 : K) := by
    rw [mark,monomial_sum_one]
    rfl
  by_cases h : z.1 = z.2 <;> simp [h,tag]

/-- The same coefficient and the same family of cuts work for every program. -/
def treeTest {t : Shape} {m w : ℕ} (s : Signal t m) (pos : 0 < m) (a : Fin w) :
    Test (state t X a : MvPolynomial (Label (Fin w) t) K) (Vertex t) (Edge t) m w where
  target := univ
  menu := wideCuts t m
  large _ h := (mem_filter.mp h).2.1
  passed := s.all_orders pos
  owner := owner t
  color U := paint t (outside U)
  wide _ h := (mem_filter.mp h).2.2
  read := weight K t a
  localize U _ := weight_local t U a
  value := probe_tree t a

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
