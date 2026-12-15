import DeltaCircuitAlgebraicComplexity.ValiantReadReference

/-! A two-slot recurrence preserves degrees while matching all sparse substitutions. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

variable {K I Q : Type} [Field K] [DecidableEq Q] [Fintype Q]
variable {D : Type} [CommRing D] [Algebra K D]

def mark (K : Type) [Field K] (i j : I) (v w : Q) : MvPolynomial (Var I Q) K :=
  X (i,v,v) * X (j,w,w)

def blend (K : Type) [Field K] : List I → ℕ → Q → Q → Q → Q → MvPolynomial (Var I Q) K
  | [], _, _, _, a, b => entry K [] a b
  | [i], _, _, _, a, b => entry K [i] a b
  | i::j::l, 0, v, w, a, b => fallback K (i::j::l) v w a b
  | i::j::l, k+1, v, w, a, b =>
      mark K i j v w * blend K l (k+1) v w a b +
      ∑ x, blend K l k v w a x * (entry K [i,j] x b - if x = b then mark K i j v w else 0)

theorem entry_units (u : Var I Q → D) (l : List I) (a b : Q)
    (id : ∀ i ∈ l, unitLayer u i) :
    aeval u (entry K l a b) = if a = b then 1 else 0 := by
  induction l with
  | nil => rw [entry]; split <;> simp
  | cons i l ih =>
    rw [skip_unit (id i (by simp))]
    exact ih (fun j hj => id j (by simp [hj]))

theorem blend_correct (u : Var I Q → D) (l : List I) (nd : l.Nodup)
    (S : Finset I) (k : ℕ) (few : S.card ≤ k) (fixed : ∀ i ∈ l, i ∉ S → unitLayer u i)
    (v w a b : Q) : aeval u (blend K l k v w a b) = aeval u (entry K l a b) := by
  induction l using List.twoStepInduction generalizing S k b with
  | nil => rw [blend]
  | singleton i => rw [blend]
  | cons_cons i j l ih _ =>
    cases k with
    | zero =>
      have id : ∀ x ∈ i::j::l, unitLayer u x :=
        fun x hx => fixed x hx (by simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero few)])
      rw [blend,fallback_unit _ _ _ _ _ _ id,entry_units _ _ _ _ id]
    | succ k =>
      obtain ⟨hi,hj,rest⟩ : i ∉ l ∧ j ∉ l ∧ l.Nodup := by
        simp only [List.nodup_cons,List.mem_cons,not_or] at nd
        exact ⟨nd.1.2,nd.2.1,nd.2.2⟩
      have fixTail := fun x (hx : x ∈ l) => fixed x (by simp [hx])
      have tail := ih rest S (k+1) few fixTail b
      rw [blend,map_add,map_mul,tail,map_sum]
      by_cases mem : i ∈ S ∨ j ∈ S
      · obtain ⟨p,hp,fresh⟩ : ∃ p ∈ S, p ∉ l :=
          mem.elim (fun h => ⟨i,h,hi⟩) (fun h => ⟨j,h,hj⟩)
        have cheap := ih rest (S.erase p) k (by rw [card_erase_of_mem hp]; omega)
          (fun x hx out => fixTail x hx
            (fun hx' => out (mem_erase.mpr ⟨fun e => fresh (e ▸ hx), hx'⟩)))
        have join := entry_append K [i,j] l a b
        rw [show [i,j] ++ l = i::j::l from rfl] at join
        rw [join,map_sum]
        simp only [map_mul,map_sub,cheap,apply_ite (aeval u),map_zero,mul_sub,
          sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
        ring
      · obtain ⟨out,out'⟩ := not_or.mp mem
        have left := fixed i (by simp) out
        have right := fixed j (by simp) out'
        have both : ∀ x ∈ [i,j], unitLayer u x := by
          intro x hx
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
          rcases hx with rfl|rfl <;> assumption
        have ref : aeval u (mark K i j v w) = 1 := by simp [mark,left _ _,right _ _]
        rw [skip_unit left,skip_unit right,ref,one_mul]
        suffices h : ∀ x : Q, aeval u (blend K l k v w a x *
            (entry K [i,j] x b - if x = b then mark K i j v w else 0)) = 0 by
          rw [sum_eq_zero (fun x _ => h x),add_zero]
        intro x
        rw [map_mul,map_sub,entry_units _ _ _ _ both,apply_ite (aeval u),ref,map_zero,
          sub_self,mul_zero]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
