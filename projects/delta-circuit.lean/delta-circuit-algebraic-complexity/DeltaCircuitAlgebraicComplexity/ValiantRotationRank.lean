import DeltaCircuitAlgebraicComplexity.ValiantRotationProduct

/-! The alternating coefficient table of the cyclic comparison is a
permutation matrix in every length, over any field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Rotation
open MvPolynomial Matrix Address

variable {I Q : Type} [Fintype Q] [DecidableEq Q]

def traceEdges (a b : Q) {d : ℕ} (x y : Word Q d) :=
  (List.range (d+1)).map (alternate a d b x y)

omit [Fintype Q] [DecidableEq Q] in
theorem trace_cons (a b : Q) {d : ℕ} (x y : Word Q (d+1)) :
    traceEdges a b x y = (x 0,b) ::
      traceEdges a (y 0) (fun j : Fin d => y j.succ) (fun j => x j.succ) := by
  unfold traceEdges
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [Function.comp_def,alternate]

omit [Fintype Q] [DecidableEq Q] in
theorem trace_ne (a b : Q) {d : ℕ} (x y : Word Q d) :
    traceEdges a b x y ≠ [] := by simp [traceEdges]

theorem tail_read (K : Type) [Field K] (a b z : Q) (d : ℕ) (x y : Word Q d)
    (e : I → Q × Q) (l : List I) (nd : l.Nodup) (eq : l.map e = traceEdges a b x y) :
    Mixed.read (pick e) l (tail K a z l) =
      if b :: List.ofFn x = List.ofFn y ++ [z] then 1 else 0 := by
  match d with
  | 0 =>
    change l.map e = [(a,b)] at eq
    obtain ⟨i,r,rfl,ei,rest⟩ := List.map_eq_cons_iff.mp eq
    have empty := List.map_eq_nil_iff.mp rest
    subst r
    rw [tail,Mixed.read,pick,ei]
    by_cases h : z = b
    · subst z
      simp [Mixed.read]
    · rw [pderiv_X_of_ne (fun he => h (congrArg (fun p : Var I Q => p.2.2) he))]
      simp [Ne.symm h]
  | 1 =>
    rw [trace_cons] at eq
    obtain ⟨i,r,rfl,ei,rest⟩ := List.map_eq_cons_iff.mp eq
    change r.map e = [(a,y 0)] at rest
    obtain ⟨j,s,rfl,ej,empty⟩ := List.map_eq_cons_iff.mp rest
    have es := List.map_eq_nil_iff.mp empty
    subst s
    rw [step K a z i j [] nd,ei,ej]
    simp [tail,domain,partner,Mixed.read,List.ofFn_succ,and_comm]
  | d+2 =>
    rw [trace_cons,trace_cons] at eq
    obtain ⟨i,r,rfl,ei,rest⟩ := List.map_eq_cons_iff.mp eq
    obtain ⟨j,s,rfl,ej,es⟩ := List.map_eq_cons_iff.mp rest
    have nonempty : s ≠ [] := fun he => trace_ne _ _ _ _ (es.symm.trans (by rw [he]; rfl))
    have recu := tail_read K a _ z d _ _ e s
      (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2 es
    rw [step K a z i j s nd,ei,ej,recu]
    have ne : s.isEmpty = false := by cases s with
      | nil => exact (nonempty rfl).elim
      | cons => rfl
    simp only [domain,partner,ne,Bool.false_eq_true,↓reduceIte,
      Finset.mem_univ,true_and,Prod.mk.injEq,List.ofFn_succ,List.cons_append,
      List.cons.injEq,ite_and]
    split_ifs <;> grind


theorem read (K : Type) [Field K] (a b : Q) {d : ℕ} (x y : Word Q (d+1))
    (e : I → Q × Q) (i : I) (l : List I) (nd : (i::l).Nodup)
    (eq : (i::l).map e = traceEdges a b x y) :
    Mixed.read (pick e) (i::l) (poly K a b i l) =
      if List.ofFn y = (List.ofFn x).rotate 1 then 1 else 0 := by
  rw [trace_cons,List.map_cons,List.cons.injEq] at eq
  rw [Mixed.read,pick,eq.1,first K a b _ i l (List.nodup_cons.mp nd).1,
    tail_read K a _ _ d _ _ e l (List.nodup_cons.mp nd).2 eq.2,
    List.ofFn_succ (f := y),List.ofFn_succ (f := x),List.rotate_cons_succ,List.rotate_zero]

def candidate (K : Type) [Field K] (n : ℕ) : MvPolynomial (Vars n) K :=
  poly K (0 : Fin (n+1)) 0 (some 0) (slots n).tail

theorem slots_eq (n : ℕ) : slots n = some 0 :: (slots n).tail := by
  simp [slots,List.ofFn_succ]

theorem small (K : Type) [Field K] (n : ℕ) :
    Formula (candidate K n) ((n+1)*((n+1)*((n+1)^2+1)+2)) := by
  simpa [candidate,slots] using cost K (0 : Fin (n+1)) 0 (some (0 : Fin (n+1))) (slots n).tail

theorem entry (K : Type) [Field K] {n : ℕ} (x y : Index n) :
    table (candidate K n) x y = if List.ofFn y = (List.ofFn x).rotate 1 then 1 else 0 := by
  have eq : (slots n).map (edges x y) = traceEdges 0 0 x y := by
    rw [edges,← List.map_map,numbering,traceEdges]
  rw [table,Matrix.of_apply,addr,← Mixed.read_coeff _ _ (pick_nodup _ (slots_nodup n) _)]
  have h := slots_nodup n
  rw [slots_eq n] at eq h ⊢
  exact read K 0 0 x y _ _ _ h eq

def shift {n : ℕ} (x : Index n) : Index n :=
  fun i => ((List.ofFn x).rotate 1).get (Fin.cast (by simp) i)

theorem ofFn_shift {n : ℕ} (x : Index n) :
    List.ofFn (shift x) = (List.ofFn x).rotate 1 := by
  let l := (List.ofFn x).rotate 1
  exact (List.ofFn_congr (show l.length = n+1 by simp [l]) l.get).symm.trans (List.ofFn_get l)

theorem rank (K : Type) [Field K] (n : ℕ) :
    (table (candidate K n)).rank = (n+1)^(n+1) := by
  classical
  have iden : (table (candidate K n)).submatrix id shift = 1 := by
    ext x y
    rw [submatrix_apply,entry,ofFn_shift,Matrix.one_apply]
    have same : (List.ofFn y).rotate 1 = (List.ofFn (id x)).rotate 1 ↔ x = y :=
      (List.rotate_injective 1).eq_iff.trans (List.ofFn_injective.eq_iff.trans eq_comm)
    simp only [same]
  have lo := rank_submatrix_le (table (candidate K n)) id shift
  rw [iden,rank_one] at lo
  have h := le_antisymm (rank_le_card_width _) lo
  simpa [Index,Word] using h

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Rotation
