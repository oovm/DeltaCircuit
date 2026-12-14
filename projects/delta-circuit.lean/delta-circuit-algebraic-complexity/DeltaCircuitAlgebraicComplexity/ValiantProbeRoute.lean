import DeltaCircuitAlgebraicComplexity.ValiantChainAddresses

/-! Select one entry of a single matrix in a long product. The two
selectors may be arbitrarily far from that matrix. The intervening
matrices are identities, and the boundary maps use a common label. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.ProbeRoute
open MvPolynomial Finset

variable {Q R : Type} [Fintype Q] [DecidableEq Q] [CommRing R]

def walk (w : ℕ → Q → Q → R) : List ℕ → Q → Q → R
  | [], a, b => if a = b then 1 else 0
  | i::l, a, b => ∑ j, walk w l a j * w i j b

theorem map_walk {K I T : Type} [Field K] [Algebra K R] [CommRing T] [Algebra K T]
    (u : Var I Q → T) (f : T →ₐ[K] R) (num : I → ℕ) (w : ℕ → Q → Q → R)
    (hw : ∀ i x y, f (u (i,x,y)) = w (num i) x y) (l : List I) (a b : Q) :
    f (aeval u (entry K l a b)) = walk w (l.map num) a b := by
  induction l generalizing b with
  | nil => by_cases h : a = b <;> simp [entry,walk,h]
  | cons i l ih => simp only [entry,map_sum,map_mul,aeval_X,hw,List.map_cons,walk,ih]

omit [Fintype Q] in
def spike (x y u v : Q) : R := if u = x ∧ v = y then 1 else 0

omit [Fintype Q] in
/-- Layer numbers are read from the output towards the input. -/
def route (l c r last : ℕ) (a b t : Q) (M : Q → Q → R) (z : Q × Q)
    (i : ℕ) (u v : Q) : R :=
  if i = 0 then spike t b u v
  else if i = l then spike z.1 t u v
  else if i = c then M u v
  else if i = r then spike t z.2 u v
  else if i = last then spike a t u v
  else if u = v then 1 else 0

private theorem hop (w : ℕ → Q → Q → R) (i : ℕ) (tail : List ℕ) (a b x y : Q)
    (hw : ∀ u v, w i u v = spike x y u v) :
    walk w (i::tail) a b = if b = y then walk w tail a x else 0 := by
  rw [walk,sum_eq_single_of_mem x (mem_univ _)]
  · simp [hw,spike]
  · intro u _ ne
    simp [hw,spike,ne]

private theorem skip (w : ℕ → Q → Q → R) (s e last : ℕ) (a b : Q)
    (h : s ≤ e) (hi : e ≤ last)
    (hw : ∀ i, s ≤ i → i < e → ∀ u v, w i u v = if u = v then 1 else 0) :
    walk w (List.range' s (last+1-s)) a b =
      walk w (List.range' e (last+1-e)) a b := by
  induction e, h using Nat.le_induction with
  | base => rfl
  | succ e he ih =>
    rw [ih (by omega) (fun i lo up => hw i lo (by omega)),
      show last+1-e = (last+1-(e+1))+1 by omega, List.range'_succ, walk,
      sum_eq_single_of_mem b (mem_univ _)]
    · simp [hw e he (by omega)]
    · intro u _ ne
      simp [hw e he (by omega),ne]

private theorem step (w : ℕ → Q → Q → R) (i last : ℕ) (a b x y : Q)
    (h : i ≤ last) (hw : ∀ u v, w i u v = spike x y u v) :
    walk w (List.range' i (last+1-i)) a b =
      if b = y then walk w (List.range' (i+1) (last+1-(i+1))) a x else 0 := by
  rw [show last+1-i = (last+1-(i+1))+1 by omega,List.range'_succ,hop w _ _ _ _ _ _ hw]

theorem read_matrix {l c r last : ℕ} (hl : 0 < l) (hc : l < c) (hr : c < r)
    (he : r < last) (a b t : Q) (M : Q → Q → R) (z : Q × Q) :
    walk (route l c r last a b t M z) (List.range (last+1)) a b = M z.2 z.1 := by
  let w := route l c r last a b t M z
  have gap (s e : ℕ) (hs : 0 < s) (se : s ≤ e) (ee : e ≤ last)
      (al : l < s ∨ e ≤ l) (ac : c < s ∨ e ≤ c) (ar : r < s ∨ e ≤ r) (v : Q) :
      walk w (List.range' s (last+1-s)) a v =
        walk w (List.range' e (last+1-e)) a v := by
    apply skip _ _ _ _ _ _ se ee
    intro i lo up u v
    simp [w,route,show i ≠ 0 by omega,show i ≠ l by omega,show i ≠ c by omega,
      show i ≠ r by omega,show i ≠ last by omega]
  have tail (j : Q) : walk w (List.range' (c+1) (last+1-(c+1))) a j =
      if j = z.2 then 1 else 0 := by
    rw [gap _ r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      step w r last a j t z.2 (by omega) (by
        intros; simp [w,route,show r ≠ 0 by omega,show r ≠ l by omega,hr.ne']),
      gap _ last (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      step w last last a t a t le_rfl (by
        intros; simp [w,route,show last ≠ 0 by omega,show last ≠ l by omega,
          show last ≠ c by omega,he.ne'])]
    simp [walk]
  rw [List.range_eq_range']
  change walk w (List.range' 0 (last+1-0)) a b = _
  rw [step w 0 last a b t b (by omega) (by intros; simp [w,route]), ite_eq_left rfl,
    gap _ l (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    step w l last a t z.1 t (by omega) (by intros; simp [w,route,hl.ne']), ite_eq_left rfl,
    gap _ c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    show last+1-c = (last+1-(c+1))+1 by omega, List.range'_succ, walk,
    sum_eq_single_of_mem z.2 (mem_univ _)]
  · rw [tail,ite_eq_left rfl,one_mul]
    simp [w,route,show c ≠ 0 by omega,hc.ne']
  · intro j _ ne
    rw [tail,ite_eq_right ne,zero_mul]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.ProbeRoute
