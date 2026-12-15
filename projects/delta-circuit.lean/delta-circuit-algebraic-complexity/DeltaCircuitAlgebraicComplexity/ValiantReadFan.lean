import DeltaCircuitAlgebraicComplexity.ValiantProbeRoute
import DeltaCircuitAlgebraicComplexity.ValiantProbeSpace

/-! Both boundary layers accept every state. Choose one arbitrary variable
per row on the left and one per column on the right. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

open ProbeRoute
variable {Q R : Type} [Fintype Q] [DecidableEq Q] [CommRing R]

omit [Fintype Q] in
def fan (l c r last : ℕ) (L H : Q → Q) (M : Q → Q → R) (z : Q × Q)
    (i : ℕ) (u v : Q) : R :=
  if i = 0 then 1
  else if i = l then spike z.1 (L z.1) u v
  else if i = c then M u v
  else if i = r then spike (H z.2) z.2 u v
  else if i = last then 1
  else if u = v then 1 else 0

theorem fan_read {l c r last : ℕ} (hl : 0 < l) (hc : l < c) (hr : c < r)
    (he : r < last) (a b : Q) (L H : Q → Q) (M : Q → Q → R) (z : Q × Q) :
    walk (fan l c r last L H M z) (List.range (last+1)) a b = M z.2 z.1 := by
  let w := fan l c r last L H M z
  have gap (s e : ℕ) (hs : 0 < s) (se : s ≤ e) (ee : e ≤ last)
      (al : l < s ∨ e ≤ l) (ac : c < s ∨ e ≤ c) (ar : r < s ∨ e ≤ r) (v : Q) :
      walk w (List.range' s (last+1-s)) a v =
        walk w (List.range' e (last+1-e)) a v := by
    apply skip _ _ _ _ _ _ se ee
    intro i lo up u v
    simp [w,fan,show i ≠ 0 by omega,show i ≠ l by omega,show i ≠ c by omega,
      show i ≠ r by omega,show i ≠ last by omega]
  have finish (v : Q) : walk w (List.range' last (last+1-last)) a v = 1 := by
    simp [walk,w,fan,show last ≠ 0 by omega,show last ≠ l by omega,show last ≠ c by omega,he.ne']
  have tail (j : Q) : walk w (List.range' (c+1) (last+1-(c+1))) a j =
      if j = z.2 then 1 else 0 := by
    rw [gap _ r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      step w r last a j (H z.2) z.2 (by omega) (by
        intros; simp [w,fan,show r ≠ 0 by omega,show r ≠ l by omega,hr.ne']),
      gap _ last (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),finish]
  have centre : walk w (List.range' c (last+1-c)) a z.1 = M z.2 z.1 := by
    rw [show last+1-c = (last+1-(c+1))+1 by omega,List.range'_succ,walk,
      sum_eq_single_of_mem z.2 (mem_univ _)]
    · rw [tail,ite_eq_left rfl,one_mul]
      simp [w,fan,show c ≠ 0 by omega,hc.ne']
    · intro j _ ne
      rw [tail,ite_eq_right ne,zero_mul]
  have start (j : Q) : walk w (List.range' 1 (last+1-1)) a j =
      if j = L z.1 then M z.2 z.1 else 0 := by
    rw [gap _ l (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      step w l last a j z.1 (L z.1) (by omega) (by intros; simp [w,fan,hl.ne']),
      gap _ c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),centre]
  rw [List.range_eq_range',List.range'_succ,walk]
  simp only [Nat.add_sub_cancel] at start
  change (∑ j, walk w (List.range' 1 last) a j * w 0 j b) = _
  simp only [start]
  simp [w,fan]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
