import DeltaCircuitAlgebraicComplexity.ValiantPairProduct

/-!
Independently vary every other internal label. The paired product has
an identity submatrix of order m^t when there are 2t matrix layers.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Paired
open MvPolynomial Matrix Address

def count : ℕ → ℕ
  | 0 => 1
  | t+1 => count t + 2

theorem count_eq (t : ℕ) : count t = 2*t+1 := by
  induction t <;> simp only [count]
  omega

variable {I Q : Type} [Fintype Q] [DecidableEq Q]

private theorem numbered {f : I → ℕ} {l : List I} {d : ℕ}
    (h : l.map f = List.range (d+2)) :
    ∃ i j r, l = i::j::r ∧ f i = 0 ∧ f j = 1 ∧
      r.map f = (List.range d).map (fun k => k+2) := by
  rw [List.range_succ_eq_map,List.range_succ_eq_map,List.map_cons,List.map_map] at h
  match l with
  | [] => contradiction
  | [_] => simp at h
  | i::j::r =>
    simp only [List.map_cons,List.cons.injEq] at h
    exact ⟨i,j,r,rfl,h⟩

private theorem shift {f : I → ℕ} {l : List I} {d : ℕ}
    (h : l.map f = (List.range d).map (fun k => k+2)) :
    l.map (fun i => f i - 2) = List.range d ∧ ∀ i ∈ l, 2 ≤ f i := by
  constructor
  · have e := congrArg (List.map (fun z : ℕ => z-2)) h
    simpa [Function.comp_def] using e
  · intro i hi
    have mem : f i ∈ l.map f := List.mem_map.mpr ⟨i,hi,rfl⟩
    rw [h] at mem
    obtain ⟨k,_,eq⟩ := List.mem_map.mp mem
    omega

open scoped Classical in
theorem encoding (K : Type) [Field K] (a : Q) (t : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (code : X → Word Q (count t)),
      Fintype.card X = Fintype.card Q ^ (t+1) ∧
      ∀ (l : List I) (f : I → ℕ), l.Nodup → l.map f = List.range (count t + 1) →
        ∀ (b : Q) (x y : X) (e : I → Q × Q),
        (∀ i ∈ l, e i = alternate a (count t) b (code x) (code y) (f i)) →
        Mixed.read (pick e) l (poly K Q l) = if x = y then 1 else 0 := by
  classical
  induction t with
  | zero =>
    refine ⟨Q,inferInstance,fun x _ => x,by simp,?_⟩
    intro l f nd order b x y e agree
    obtain ⟨i,j,r,rfl,fi,fj,rest⟩ := numbered (d := 0) order
    have empty : r = [] := List.map_eq_nil_iff.mp rest
    subst r
    rw [step K _ _ _ nd,agree i (by simp),agree j (by simp),fi,fj]
    simp [count,alternate,Mixed.read,poly]
  | succ t ih =>
    obtain ⟨X,inst,code,card,check⟩ := ih
    let enc : Q × X → Word Q (count t + 2) := fun x => Fin.cons x.1 (Fin.cons a (code x.2))
    refine ⟨Q × X,inferInstance,enc,?_,?_⟩
    · rw [Fintype.card_prod,card,pow_succ' _ (t+1)]
    intro l f nd order b x y e agree
    obtain ⟨i,j,r,rfl,fi,fj,rest⟩ := numbered (d := count t+1) order
    obtain ⟨hr,large⟩ := shift rest
    rw [step K _ _ _ nd,agree i (by simp),agree j (by simp),fi,fj]
    have tail := check r (fun i => f i-2) (List.nodup_cons.mp
      (List.nodup_cons.mp nd).2).2 hr a x.2 y.2 e (by
        intro k hk
        rw [agree k (by simp [hk])]
        have hi := large k hk
        have val := Nat.sub_add_cancel hi
        conv_lhs => arg 6; rw [← val]
        simp [count,alternate,enc])
    rw [tail]
    simp [count,alternate,enc,Prod.ext_iff,ite_and]

omit [Fintype Q] [DecidableEq Q] in
private theorem recode {d k : ℕ} (h : d = k) (a b : Q) (x y : Word Q k) (i : ℕ) :
    alternate a d b (x ∘ Fin.cast h) (y ∘ Fin.cast h) i = alternate a k b x y i := by
  subst k
  rfl

private theorem subrank (K : Type) [Field K] {n t : ℕ} (len : n+1 = count t) :
    (n+1)^(t+1) ≤ (table (poly K (Fin (n+1)) (slots n))).rank := by
  classical
  obtain ⟨X,inst,code,card,check⟩ := encoding (I := Option (Fin (n+1))) K
    (0 : Fin (n+1)) t
  let emb : X → Index n := fun x => code x ∘ Fin.cast len
  have iden : (table (poly K (Fin (n+1)) (slots n))).submatrix emb emb = 1 := by
    ext x y
    rw [submatrix_apply,table,Matrix.of_apply,addr,← Mixed.read_coeff _ _ (pick_nodup _ (slots_nodup n) _),
      Matrix.one_apply]
    apply check _ number (slots_nodup n) (by rw [← len,numbering]) 0 x y
    intro i _
    exact recode len 0 0 (code x) (code y) _
  have h := rank_submatrix_le (table (poly K (Fin (n+1)) (slots n))) emb emb
  rw [iden,rank_one,card,Fintype.card_fin] at h
  exact h

theorem rank (K : Type) [Field K] (t : ℕ) :
    (2*t+1)^(t+1) ≤ (table (poly K (Fin (2*t+1)) (slots (2*t)))).rank :=
  subrank K (count_eq t).symm

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Paired
