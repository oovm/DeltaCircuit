import DeltaCircuitAlgebraicComplexity.ValiantWireEmbedding

/-! Test both universal polynomial budgets on one finite equality table. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Fork MvPolynomial Chain.Live Chain.Sweep
open scoped Classical

variable {K : Type} [Field K] {k m w t : ℕ}

def wireCount (m : ℕ) := max (2^m) (Fintype.card (Edge (tower m)))

def menuSize (m : ℕ) := (wideCuts (tower m) m).card

/-- Index and width are chosen using numerical upper bounds alone. -/
structure FitsBoth (k m w t : ℕ) : Prop where
  large : 8*k+1 ≤ m
  tall : m < w
  room : size (tower m) < w
  cuts : k * menuSize m < w
  path : k * (Chain.sizeIndex (List.range (wireCount m+1)) (Fin w) + 1)^k ≤ 2^t
  overhead : Chain.Live.allowance (wireCount m) t < w^(8*k+1)

theorem common_scale (h : 8*k+1 ≤ m) (W : ℕ) : ∃ w > W, ∃ t, FitsBoth k m w t := by
  obtain ⟨w,t,hw,fit,few⟩ := Chain.Live.scale k k (wireCount m) (8*k+1)
    (W + m + size (tower m) + k * menuSize m)
  rw [Nat.choose_self,mul_one] at few
  exact ⟨w,by omega,t,h,by omega,by omega,by omega,fit,few⟩

def Cheap (K : Type) [Field K] (k m w : ℕ) : Prop :=
  ∃ b < w^(8*k+1), WireSum K (Fin (wireCount m)) m w b

theorem FitsBoth.path_cheap (s : FitsBoth k m w t)
    (run : ∀ n, Formula ((Path.family K).poly n) (k * (n+1)^k)) : Cheap K k m w := by
  have pos : 0 < w := (Nat.zero_le _).trans_lt s.tall
  let a : Fin w := ⟨0,pos⟩
  have long : 2^m < 2*(wireCount m + 1) := by
    have : 2^m ≤ wireCount m := le_max_left _ _
    omega
  obtain ⟨_,tr,cost⟩ := Path.project_formula
    (Chain.branch K (List.range (wireCount m+1)) a a) (run _)
  have small : Formula (Chain.entry K (List.range (wireCount m+1)) a a) (2^t) :=
    ⟨_,tr,cost.trans s.path⟩
  exact wireSum_of_expansion (pack_formula small long s.large pos s.overhead)

theorem FitsBoth.tree_index (s : FitsBoth k m w t) :
    schedule (Nat.pair m w) = tower m ∧ w ≤ Nat.pair m w + 1 ∧ Nat.pair m w + 1 ≤ w^3 := by
  have tall := s.tall
  have room := s.room
  have le := Nat.right_le_pair m w
  refine ⟨?_,by omega,?_⟩
  · have fit : size (tower m) ≤ Nat.pair m w + 1 := by omega
    simp [schedule,fit]
  · have large := s.large
    rw [Nat.pair,ite_eq_left tall]
    calc
      _ ≤ w*w+w := by omega
      _ ≤ w*w+w*w := Nat.add_le_add_left (Nat.le_mul_self w) _
      _ ≤ w^3 := by nlinarith [Nat.mul_le_mul_left (w*w) (show 2 ≤ w by omega)]

theorem FitsBoth.tree_cheap (s : FitsBoth k m w t)
    (run : ∀ n, Computes .branch ((Fork.family K schedule).poly n) (k * (n+1)^k)) :
    Cheap K k m w := by
  let n := Nat.pair m w
  obtain ⟨shape,wide,cap⟩ := s.tree_index
  have pr : Computes .branch
      (state (tower m) X (0 : Fin (n+1)) : MvPolynomial (Label (Fin (n+1)) (tower m)) K)
      (k * (n+1)^k) := by
    have r := run n
    change Computes .branch
      (state (schedule n) X (0 : Fin (n+1)) : MvPolynomial (Label (Fin (n+1)) (schedule n)) K)
      (k * (n+1)^k) at r
    change schedule n = _ at shape
    rw [shape] at r
    exact r
  have pos := s.large
  have hw := s.tall
  have h := (treeTest (towerSignal m) (by omega) (0 : Fin (n+1))).of_program pr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Edge (tower m)) ≤ Fintype.card (Fin (wireCount m)) by
      rw [Fintype.card_fin]; exact le_max_right _ _)
  refine ⟨_,?_,(h.restrict wide).pad e⟩
  change k * (n+1)^k * menuSize m < w^(8*k+1)
  rw [mul_comm k,mul_assoc,pow_succ]
  have bound : (n+1)^k ≤ w^(8*k) := by
    refine (Nat.pow_le_pow_left cap k).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact (Nat.mul_le_mul_right _ bound).trans_lt (Nat.mul_lt_mul_of_pos_left s.cuts
    (pow_pos (by omega) _))

/-- One finite obstruction for arbitrarily large budgets suffices. There is no
uniformity requirement on the choice of width or on other numbers of wires. -/
def FiniteObstructions (K : Type) [Field K] : Prop :=
  ∀ N : ℕ, ∃ k ≥ N, ∃ m w t, FitsBoth k m w t ∧ ¬ Cheap K k m w

theorem budget_cap {a d : ℕ} (h : max a d ≤ k) (n : ℕ) :
    a * (n+1)^d ≤ k * (n+1)^k :=
  Nat.mul_le_mul (le_of_max_le_left h)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_of_max_le_right h))

theorem FiniteObstructions.first_two (hard : FiniteObstructions K) :
    VF K ⊂ VBP K ∧ VBP K ⊂ VP K := by
  constructor
  · refine ⟨vf_subset_vbp,fun back => ?_⟩
    obtain ⟨_,a,d,h⟩ := back (Path.family_in_vbp K)
    obtain ⟨k,hk,m,w,t,ok,exclude⟩ := hard (max a d)
    apply exclude
    apply ok.path_cheap
    intro n
    obtain ⟨i,tr,le⟩ := h n
    exact ⟨i,tr,le.trans (budget_cap hk n)⟩
  · refine ⟨vbp_subset_vp,fun back => ?_⟩
    obtain ⟨_,a,d,h⟩ := back (scheduled_in_vp K)
    obtain ⟨k,hk,m,w,t,ok,exclude⟩ := hard (max a d)
    exact exclude (ok.tree_cheap fun n => (h n).weaken (budget_cap hk n))

theorem WireBound.finiteObstructions (hard : WireBound K) : FiniteObstructions K := by
  intro k
  obtain ⟨m,hm,h⟩ := hard (8*k+1)
  obtain ⟨W,bound⟩ := h (Fin (wireCount m))
  obtain ⟨w,hw,t,ok⟩ := common_scale hm W
  refine ⟨k,le_rfl,m,w,t,ok,?_⟩
  rintro ⟨b,lt,cheap⟩
  exact (not_lt_of_ge (bound w hw b cheap)) lt

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
