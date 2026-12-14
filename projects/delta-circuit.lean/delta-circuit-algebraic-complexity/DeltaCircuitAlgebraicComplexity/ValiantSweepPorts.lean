import DeltaCircuitAlgebraicComplexity.ValiantSweepWeights
import DeltaCircuitAlgebraicComplexity.ValiantPathSplice

/-! Rows occupy the false side. Each internal edge carries two independently
chosen states. On a connected path their integer contributions cancel. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

abbrev Ports (Q : Type) (d : ℕ) := PathWord Q d × PathWord Q d
abbrev Side := ℕ → Bool

variable {Q : Type} {d : ℕ} {c e : Side} {w : Fin d → ℤ}

def join (c : Side) (x y : Ports Q d) : Ports Q d :=
  (fun i => if c i.val then y.1 i else x.1 i,
   fun i => if c (i.val+1) then y.2 i else x.2 i)

def line (x : PathWord Q d) : Ports Q d := (x,x)

variable [Fintype Q]

def net (w : Fin d → ℤ) (x : Ports Q d) :=
  ∑ i, w i * (digit (x.1 i) - digit (x.2 i))

def localNet (w : Fin d → ℤ) (c : Side) (x : Ports Q d) :=
  ∑ i, w i * ((if c i.val then 0 else digit (x.1 i)) -
    (if c (i.val+1) then 0 else digit (x.2 i)))

theorem net_line (w : Fin d → ℤ) (x : PathWord Q d) : net w (line x) = 0 := by
  simp [net,line]

theorem net_join (w : Fin d → ℤ) (c : Side) (u x : Ports Q d) :
    net w (join c u x) = localNet w c u + (net w x - localNet w c x) := by
  unfold net localNet
  rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases h : c i.val <;> cases k : c (i.val+1) <;> simp [join,h,k] <;> ring

def region (Q : Type) [Fintype Q] (w : Fin d → ℤ) (c : Side) :
    Region (Ports Q d) (net w) where
  mix := join c
  score := localNet w c
  same x := by ext i <;> simp [join]
  overwrite x y z := by
    apply Prod.ext <;> funext i
    · cases h : c i.val <;> simp [join,h]
    · cases h : c (i.val+1) <;> simp [join,h]
  localScore x y := by
    apply sum_congr rfl
    intro i _
    cases h : c i.val <;> cases k : c (i.val+1) <;> simp [join,h,k]
  move x u h := by rw [net_join]; omega

def Within (d : ℕ) (c e : Side) := ∀ i ≤ d, c i = false → e i = false
def Separate (d : ℕ) (c e : Side) := ∀ i ≤ d, c i = false → e i = true

theorem nested (Q : Type) [Fintype Q] (w : Fin d → ℤ) (h : Within d c e) :
    Inside (region Q w c) (region Q w e) := by
  constructor <;> intro x y z <;> apply Prod.ext <;> funext i
  · cases hc : c i.val <;> simp [region,join,hc,h i.val i.isLt.le]
  · cases hc : c (i.val+1) <;> simp [region,join,hc,h _ i.isLt]
  · cases hc : c i.val <;> simp [region,join,hc,h i.val i.isLt.le]
  · cases hc : c (i.val+1) <;> simp [region,join,hc,h _ i.isLt]

theorem disjoint (Q : Type) [Fintype Q] (w : Fin d → ℤ) (h : Separate d c e) :
    Apart (region Q w c) (region Q w e) := by
  constructor <;> intro x y z <;> apply Prod.ext <;> funext i
  · cases hc : c i.val <;> simp [region,join,hc,h i.val i.isLt.le]
  · cases hc : c (i.val+1) <;> simp [region,join,hc,h _ i.isLt]
  · cases hc : c i.val <;> simp [region,join,hc,h i.val i.isLt.le]
  · cases hc : c (i.val+1) <;> simp [region,join,hc,h _ i.isLt]

theorem thin (hw : Separates Q w) (c : Side) (t : ℤ) :
    (univ.filter fun x : PathWord Q d => (region Q w c).score (line x) = t).card ≤
      Fintype.card Q ^ (d-(boundary c d).card) := by
  let T := univ.filter fun x : PathWord Q d => (region Q w c).score (line x) = t
  rcases T.eq_empty_or_nonempty with empty | has
  · change T.card ≤ _
    simp [empty]
  obtain ⟨x,hx⟩ := has
  rw [← across_card]
  refine (card_le_card (show T ⊆ fixedAt x (across d c) from ?_)).trans (fixed_card _ _)
  intro y hy
  refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
  let code := fun (z : PathWord Q d) (j : Fin d) => (!c j.val, !c (j.val+1), z j)
  have key (z : PathWord Q d) : (region Q w c).score (line z) =
      ∑ j, w j * signed (code z j) := by
    change localNet w c (line z) = _
    unfold localNet
    apply sum_congr rfl
    intro j _
    cases h : c j.val <;> cases k : c (j.val+1) <;> simp [code,signed,line,h,k]
  have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  rw [key,key] at eq
  have same := hw _ _ eq i
  have ne := (mem_filter.mp hi).2
  cases u : c i.val <;> cases v : c (i.val+1) <;>
    simp [code,signed,u,v] at same ne <;> exact digit_inj same

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
