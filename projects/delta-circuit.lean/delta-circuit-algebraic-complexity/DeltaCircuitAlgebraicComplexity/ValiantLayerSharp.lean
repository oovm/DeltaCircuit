import DeltaCircuitAlgebraicComplexity.ValiantLayerHierarchy

/-!
There are only L-1 free states in a prescribed entry of L matrices.
Keep the last transition out of the state count. This gives the exact
single-program width threshold, including when the width grows.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.LayerProgram
open MvPolynomial Finset Address Matrix

variable {K R X : Type} [Field K] {n r N : ℕ}

theorem Split.rank_le [Fintype X] {M : Matrix X X K} (s : Split (fun x y => M x y) N) :
    M.rank ≤ N := by
  obtain ⟨B,inst,f,g,c,e⟩ := s
  let P : Protocol B Unit X K := ⟨fun _ _ => (),f,fun i _ => g i⟩
  have h : M = P.output := Matrix.ext e
  rw [h]
  exact P.rank_le.trans (by simpa using c)

variable [Fintype R] [DecidableEq R]

theorem sharp_response (w : Labels (Slot n) (Fin (n+1)) R K) (i : Slot n) (l : List (Slot n))
    (nd : (i::l).Nodup) (a b : R) :
    Split (fun x y => response w (i::l) a b (edges x y)) (Fintype.card R ^ l.length) := by
  induction l generalizing i b with
  | nil =>
    have one : Split (fun _ _ : Index n => (1 : K)) (Fintype.card R ^ ([] : List (Slot n)).length) :=
      ⟨Unit,inferInstance,fun _ _ => 1,fun _ _ => 1,by simp,by simp⟩
    have eq (x y : Index n) :
        response w [i] a b (edges x y) = w.weight (i,a,b) (edges x y i) * 1 := by
      rw [peel w i [] nd,sum_eq_single_of_mem a (mem_univ _)]
      · simp [response,run,Chain.entry,Mixed.powers]
      · intro j _ ne
        simp [response,run,Chain.entry,Ne.symm ne]
    simp_rw [eq]
    exact split_slot one i (w.weight (i,a,b))
  | cons j l ih =>
    rw [List.length_cons,pow_succ']
    simp_rw [peel w i (j::l) nd]
    apply split_sum
    intro k
    exact split_slot (ih j (List.nodup_cons.mp nd).2 k) i (w.weight (i,k,b))

theorem Term.sharp {p : MvPolynomial (Vars n) K} (t : Term r p) :
    Split (fun x y => table p x y) (r^(n+1)) := by
  obtain ⟨k,hk,w,l,a,b,ord,rfl⟩ := t
  have len : l.length = n+2 := ord.length_eq.trans (by simp [slots])
  cases l with
  | nil => simp at len
  | cons i l =>
    have eq : (fun x y => table (run w (i::l) a b) x y) =
        (fun x y => response w (i::l) a b (edges x y)) := by
      funext x y
      rw [table,Matrix.of_apply,addr,response,powers_perm (ord.map _)]
    rw [eq]
    obtain ⟨B,inst,f,g,c,e⟩ := sharp_response w i l (ord.nodup_iff.mpr (slots_nodup n)) a b
    rw [Fintype.card_fin,Nat.succ.inj len] at c
    exact ⟨B,inst,f,g,c.trans (Nat.pow_le_pow_left hk _),e⟩

theorem sharp_rank {p : MvPolynomial (Vars n) K} (t : Term r p) :
    (table p).rank ≤ r^(n+1) := t.sharp.rank_le

theorem term_width {p : MvPolynomial (Vars n) K} (t : Term r p)
    (h : (table p).rank = (n+1)^(n+1)) : n+1 ≤ r := by
  have cap := sharp_rank t
  rw [h] at cap
  by_contra! h
  exact (Nat.pow_lt_pow_left h (Nat.succ_ne_zero _)).not_ge cap

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.LayerProgram
