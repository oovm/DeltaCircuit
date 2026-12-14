import DeltaCircuitAlgebraicComplexity.ValiantCutBuckets

/-! Bound all channels in a formula at once. Each profile may choose its
own cut. Equal cuts are added together, even across different profiles. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
open Mixed Profile Finset
open scoped Classical

variable {K Q : Type} [Field K] {a b : Q} {d m p t : ℕ}

def stock (d t : ℕ) := shapes (4*t+1) (List.range (d+1))
abbrev Index (d t : ℕ) := Fin (stock d t).length
def design (i : Index d t) := plan ((stock d t).get i)
def allowance (d t : ℕ) := groupBound (d+1) t * 2^(4*t+2)

theorem design_ok (i : Index d t) : (design i).Legal (List.range (d+1)) (4*t+1) :=
  (plans_valid _ _).2 _ (List.mem_map.mpr ⟨_,List.get_mem (stock d t) i,rfl⟩)

theorem enough_blocks (long : 2^m < 2*(d+1)) (i : Index d t) :
    Partitioned d m (design i).blocks := by
  obtain ⟨ord,ne,le,_⟩ := design_ok i
  rw [List.length_range] at le
  exact ⟨ord,ne,(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (long.trans_le le)⟩

theorem allowance_le (d t : ℕ) :
    (∑ i : Index d t, 2^(design i).bits) ≤ allowance d t := by
  have cnt := (plans_valid (List.range (d+1)) t).1
  rw [plans,List.length_map,List.length_range] at cnt
  have each (i : Index d t) (_ : i ∈ univ) : 2^(design i).bits ≤ 2^(4*t+2) := by
    have up := (design_ok i).2.2.2
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine (sum_le_card_nsmul _ _ _ each).trans ?_
  rw [card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ cnt

def Admits (d m t : ℕ) (c : Index d t → Color) : Prop :=
  ∀ i, BlockCut.Respects (c i) (design i).blocks ∧ m ≤ (across d (c i)).card

theorem assignments (t : ℕ) (long : 2^m < 2*(d+1)) :
    ∃ c, Admits d m t c := by
  choose c ok S sub size using fun i : Index d t => (enough_blocks long i).test
  exact ⟨c,fun i => ⟨ok i,(size i).symm.le.trans (card_le_card (sub i))⟩⟩

def SharedError (d m p : ℕ) (a b : Q) (f : Index d t → Input Q → K)
    (c : Index d t → Color) : Prop :=
  ∃ (u v : Color) (x y : PathWord Q d), let z := splice a b u x y
    u ∈ labels c ∧ v ∈ labels c ∧ u ≠ v ∧
    bucket c f u (legal a b x) ≠ 0 ∧ bucket c f u (legal a b y) ≠ 0 ∧
    m < (faults d z).card + p ∧ bucket c f u z ≠ 0 ∧ bucket c f v z ≠ 0

theorem list_sum {A : Type} (l : List A) (g : A → K) :
    (l.map g).sum = ∑ i, g (l.get i) := by
  have eq := congrArg (fun v : List A => (v.map g).sum) (List.ofFn_get l)
  rw [← eq,List.map_ofFn,List.sum_ofFn]
  rfl

variable [Fintype Q]

/-- One and the same list of actual functions works for *every* assignment. -/
theorem product_buckets (rep : ByProducts K (List.range (d+1)) a b t)
    (hp : p ≤ m) (hd : m ≤ d)
    (few : allowance d t * m.choose p < Fintype.card Q ^ p) :
    ∃ f : Index d t → Input Q → K,
      (∀ e, target K (List.range (d+1)) a b e = ∑ i, f i e) ∧
      (∀ i c, BlockCut.Respects c (design i).blocks →
        Separated (view a b d c (f i)) (2^(design i).bits)) ∧
      ∀ c, Admits d m t c → SharedError d m p a b f c := by
  obtain ⟨u,ok,eq⟩ := rep
  let f := fun i : Index d t => fun e : Input Q => ∑ j, u ((stock d t).get i) j (pick e)
  have sum (e) : target K (List.range (d+1)) a b e = ∑ i, f i e :=
    (eq e).trans (list_sum (stock d t) (fun s => ∑ j, u s j (pick e)))
  have low (i : Index d t) (c : Color) (h : BlockCut.Respects c (design i).blocks) :
      Separated (view a b d c (f i)) (2^(design i).bits) := by
    have hv := product_view a b d (ok ((stock d t).get i)) h
    rw [Fintype.card_fin] at hv
    exact hv
  refine ⟨f,sum,low,fun c hc => ?_⟩
  exact bucket_conflict c (fun i => (hc i).2) (fun i => low i _ (hc i).1) sum hp hd
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (allowance_le d t)) few)

theorem formula_buckets [DecidableEq Q]
    (small : Formula (entry K (List.range (d+1)) a b) (2^t))
    (long : 2^m < 2*(d+1)) (hp : p ≤ m) (hd : m ≤ d)
    (few : allowance d t * m.choose p < Fintype.card Q ^ p) :
    (∃ c, Admits d m t c) ∧
    ∃ f : Index d t → Input Q → K,
      (∀ e, target K (List.range (d+1)) a b e = ∑ i, f i e) ∧
      (∀ i c, BlockCut.Respects c (design i).blocks →
        Separated (view a b d c (f i)) (2^(design i).bits)) ∧
      ∀ c, Admits d m t c → SharedError d m p a b f c :=
  ⟨assignments t long,product_buckets
    (products_of_formula List.nodup_range (by simp) small) hp hd few⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
