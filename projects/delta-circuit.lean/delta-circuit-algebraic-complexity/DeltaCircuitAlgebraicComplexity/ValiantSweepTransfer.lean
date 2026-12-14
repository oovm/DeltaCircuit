import DeltaCircuitAlgebraicComplexity.ValiantLaminarBound
import DeltaCircuitAlgebraicComplexity.ValiantEdgeProbe

/-! The original partitions may overlap. Only the regions used for row
elimination must be ordered. Pay for each port changing its owner. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live Mixed Profile
open scoped Classical

variable {Q K J : Type} [Field K] {d m : ℕ} {a b : Q}

def moved (d : ℕ) (c e : Side) (k : ℕ) :=
  univ.filter fun i : Fin d => c (i.val+k) = false ∧ e (i.val+k) = true

abbrev Msg (Q : Type) (d : ℕ) (c e : Side) :=
  (↥(moved d c e 0) → Q) × (↥(moved d c e 1) → Q)

def fee (d : ℕ) (c e : Side) := (moved d c e 0).card + (moved d c e 1).card
def transfer (d : ℕ) (c e : Side) := fee d c e + fee d e c

def tell (c e : Side) (x : Ports Q d) : Msg Q d c e :=
  (fun i => x.1 i.val,fun i => x.2 i.val)

def fill (a : Q) {c e : Side} (s : Msg Q d c e) : Ports Q d :=
  (fun i => if h : i ∈ moved d c e 0 then s.1 ⟨i,h⟩ else a,
   fun i => if h : i ∈ moved d c e 1 then s.2 ⟨i,h⟩ else a)

def rebuild (a : Q) (c e : Side) (s : Msg Q d c e) (t : Msg Q d e c)
    (x y : Ports Q d) := join e (join c x (fill a t)) (join c (fill a s) y)

theorem faithful (a : Q) (c e : Side) (x y : Ports Q d) :
    rebuild a c e (tell c e x) (tell e c y) x y = join c x y := by
  apply Prod.ext <;> funext i
  · cases h : c i.val <;> cases k : e i.val <;> simp [rebuild,join,fill,tell,moved,h,k]
  · cases h : c (i.val+1) <;> cases k : e (i.val+1) <;> simp [rebuild,join,fill,tell,moved,h,k]

variable [Fintype Q]

theorem transferred (a b : Q) (c e : Side) (d : ℕ)
    {l : List (List ℕ)} {u : (ℕ → Var ℕ Q) → K}
    (hf : Factored l u) (ok : BlockCut.Respects e l) :
    Separated (fun x y : Ports Q d => u (pick (input a b (join c x y))))
      (Fintype.card Q ^ transfer d c e) := by
  let g := fun (s : Msg Q d c e) (t : Msg Q d e c) (x y : Ports Q d) =>
    u (pick (input a b (rebuild a c e s t x y)))
  have one (s : Msg Q d c e) (t : Msg Q d e c) : Separated (g s t) 1 := by
    have loc : Local e (fun x y => pick (input a b (rebuild a c e s t x y))) := by
      intro i
      constructor
      · intro h x y z
        exact (read_local a b d e i).1 h (join c x (fill a t)) (join c (fill a s) y)
          (join c (fill a s) z)
      · intro h x y z
        exact (read_local a b d e i).2 h (join c x (fill a t)) (join c (fill a s) y)
          (join c z (fill a t))
    exact BlockCut.product loc (line (fun _ => a)) (line (fun _ => a)) hf ok
  have le := EdgeProbe.coded (g := g) (tell c e) (tell e c) one
  simpa only [g,faithful,Msg,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
    transfer,fee,pow_add] using le

theorem saving [Fintype J] {u : J → (ℕ → Var ℕ Q) → K} {c : J → Side}
    (blocks : J → List (List ℕ)) (e : J → Side) {level : J → ℕ}
    (ord : Ordered d c level)
    (large : ∀ i, m + transfer d (c i) (e i) ≤ (boundary (c i) d).card)
    (locality : ∀ i, Factored (blocks i) (u i))
    (ok : ∀ i, BlockCut.Respects (e i) (blocks i))
    (eq : ∀ z, target K (List.range (d+1)) a b z = ∑ j, u j (pick z)) :
    Fintype.card Q ^ m ≤ Fintype.card J := by
  let g := fun i (z : Ports Q d) => u i (pick (input a b z))
  let r := fun i => Fintype.card Q ^ transfer d (c i) (e i)
  have bound := weighted (a := a) (b := b) g r ord
    (fun i => transferred a b (c i) (e i) d (locality i) (ok i)) (fun z => eq _)
  let _ : Nonempty Q := ⟨a⟩
  have pos := Fintype.card_pos (α := Q)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos d)
  apply (Nat.mul_le_mul_left _ bound).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ _j : J, Fintype.card Q ^ d := by
      apply sum_le_sum
      intro i _
      have size : (boundary (c i) d).card ≤ d :=
        (card_filter_le _ _).trans (card_range d).le
      have ge := large i
      unfold r
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right pos (by omega)
    _ = _ := by simp

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
