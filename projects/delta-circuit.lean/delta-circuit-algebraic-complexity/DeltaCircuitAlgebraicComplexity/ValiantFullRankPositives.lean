import DeltaCircuitAlgebraicComplexity.ValiantAnchoredPermutation

/-! An ordinary small formula has full alternating rank, answers every
connected path correctly and has only zeroes and ones on the table. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Rotation
open Finset Matrix MvPolynomial Address

theorem path_trace {I Q : Type} (e : I → Q × Q) (a b : Q) (d : ℕ) (l : List I)
    (len : l.length = d+1) (h : wires e l a b) :
    ∃ x : Word Q d, l.map e = traceEdges a b x x := by
  induction d generalizing l b with
  | zero =>
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp len
    rw [wires,wires] at h
    exact ⟨Fin.elim0,congrArg (fun t => [t]) (Prod.ext h.2.symm h.1)⟩
  | succ d ih =>
    cases l with
    | nil => simp at len
    | cons i l =>
      rw [wires] at h
      obtain ⟨x,hx⟩ := ih _ l (Nat.succ.inj len) h.2
      refine ⟨Fin.cons (e i).1 x,?_⟩
      rw [trace_cons,List.map_cons,hx]
      simp [← h.1]

variable {n : ℕ}

theorem path_address (e : LayerProgram.Slot n → Fin (n+1) × Fin (n+1))
    (h : wires e (slots n) 0 0) :
    ∃ x : Index n, Mixed.powers ((slots n).map (pick e)) = addr x x := by
  obtain ⟨x,hx⟩ := path_trace e 0 0 (n+1) (slots n) (by simp [slots]) h
  have eq : (slots n).map e = (slots n).map (edges x x) := by
    rw [hx,edges,← List.map_map,numbering,traceEdges]
  refine ⟨x,congrArg Mixed.powers (List.map_congr_left ?_)⟩
  intro i hi
  exact congrArg (fun z => (i,z)) (List.map_eq_map_iff.mp eq i hi)

def desired (K : Type) [Field K] (x y : Index n) : K :=
  1 - if x ≠ flat 0 ∧ perm x = y then 1 else 0

theorem diagonal (K : Type) [Field K] (x : Index n) : desired K x x = 1 := by
  have h : ¬(x ≠ flat 0 ∧ perm x = x) := fun e => no_fixed x e.1 e.2
  simp [desired,h]

def exceptional (n : ℕ) : Finset (Vars n →₀ ℕ) :=
  univ.image (fun t : Fin (n+1) × Fin (n+1) => addr (flat t.1) (flat t.2))

theorem outside (K : Type) [Field K] (x y : Index n) (h : addr x y ∉ exceptional n) :
    1 - table (candidate K n) x y = desired K x y := by
  have hxy (a b : Fin (n+1)) : ¬ (x = flat a ∧ y = flat b) := by
    rintro ⟨rfl,rfl⟩
    exact h (mem_image.mpr ⟨(a,b),mem_univ _,rfl⟩)
  simp only [entry,← ofFn_shift,List.ofFn_injective.eq_iff,desired]
  by_cases e : shift x = x
  · obtain ⟨a,rfl⟩ := (fixed _).mp e
    have ne (b) : y ≠ flat b := fun eq => hxy a b ⟨rfl,eq⟩
    simp [perm,e,ne,eq_comm]
  · have nz : x ≠ flat 0 := by rintro rfl; exact e (shift_flat _)
    simp [perm,e,nz,eq_comm]

theorem prescribe (K : Type) [Field K] (n : ℕ) (f : Index n → Index n → K) :
    ∃ p : MvPolynomial (Vars n) K, ∀ x y, table p x y = f x y := by
  classical
  refine ⟨∑ z : Index n × Index n, monomial (addr z.1 z.2) (f z.1 z.2),?_⟩
  intro x y
  rw [table,Matrix.of_apply,coeff_sum,sum_eq_single_of_mem (x,y) (mem_univ _)]
  · simp
  · intro z _ ne
    have h : addr z.1 z.2 ≠ addr x y := fun eq => ne (Address.injective (a₁ := z) (a₂ := (x,y)) eq)
    simp [h]


def fullBudget (n : ℕ) :=
  n*((n+1)*(n+1)) + ((n+1)+(n+1)) + (n+1)*((n+1)*((n+1)^2+1)+2)
    + (n+1)^2*(n+3) + 1

theorem construct (K : Type) [Field K] (n : ℕ) :
    ∃ q : MvPolynomial (Vars n) K, Formula q (fullBudget n) ∧
      ∀ x y, table q x y = desired K x y := by
  classical
  obtain ⟨s,tr,count⟩ := rectangle_tree K (liveSet n) (by
    intro i
    refine ⟨(0,0),?_⟩
    cases i with
    | none => simp [liveSet]
    | some j => simp [liveSet]; split <;> simp) (slots n) (by simp [slots])
  rw [live_count] at count
  obtain ⟨j,t,c⟩ := small K n
  obtain ⟨p,hp⟩ := prescribe K n (desired K)
  have base := tr.sub t
  obtain ⟨q,⟨k,u,hk⟩,hit,keep⟩ := Repair.overwrite
    (show Formula _ (s+j+1) from ⟨_,base,le_rfl⟩) p (exceptional n)
    (i := n+2) (by
      intro d hd
      obtain ⟨z,_,rfl⟩ := mem_image.mp hd
      exact (Address.degree _ _).le)
  refine ⟨q,⟨k,u,hk.trans ?_⟩,?_⟩
  · have size : (exceptional n).card ≤ (n+1)^2 := by
      unfold exceptional
      apply card_image_le.trans
      simp [pow_two]
    have cap := Nat.mul_le_mul_right (n+2+1) size
    change s+j+1+(exceptional n).card*(n+2+1)+1 ≤ _
    rw [show (n+2+1 : ℕ) = n+3 by rfl] at cap ⊢
    unfold fullBudget
    omega
  · intro x y
    by_cases h : addr x y ∈ exceptional n
    · exact (hit _ h).trans (hp x y)
    · rw [table,Matrix.of_apply,keep _ h,coeff_sub,rectangle_read]
      exact outside K x y h

theorem full_rank_positives (K : Type) [Field K] (n : ℕ) :
    ∃ q : MvPolynomial (Vars n) K, Formula q (fullBudget n) ∧
      (∀ e, wires e (slots n) 0 0 →
        q.coeff (Mixed.powers ((slots n).map (pick e))) = 1) ∧
      (table q).rank = (n+1)^(n+1) ∧ (∀ x y, table q x y = 0 ∨ table q x y = 1) := by
  obtain ⟨q,c,eq⟩ := construct K n
  refine ⟨q,c,?_,?_,?_⟩
  · intro e h
    obtain ⟨x,hx⟩ := path_address e h
    rw [hx]
    exact (eq x x).trans (diagonal K x)
  · simpa [Index,Word] using anchored_rank (table q) (flat 0) perm perm_inj eq
  · intro x y
    rw [eq,desired]
    split <;> simp

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Rotation
