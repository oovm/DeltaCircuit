import DeltaCircuitAlgebraicComplexity.ValiantFormulaProbes
import DeltaCircuitAlgebraicComplexity.ValiantProbeRoute

/-! A quartic leaf lower bound for the actual complete chain over any field.
One bank varies one column and one row. Every bank extracts all entries
of the same middle matrix as independent first-order responses. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Quartic
open ProbeSpace ProbeRoute MvPolynomial TrivSqZeroExt

variable {K : Type} [Field K] {n d : ℕ}

abbrev State (n : ℕ) := Fin (n+1)
abbrev PairAt (n : ℕ) := State n × State n
abbrev Bank (n d : ℕ) := Fin d × State n

def middle (K : Type) [Field K] (u v : State n) : Jet K (PairAt n) :=
  inr (Pi.single (v,u) 1)

def input (K : Type) [Field K] (g : Bank n d) (x : Vars n) (z : PairAt n) :
    Jet K (PairAt n) :=
  route (g.1.val+1) (d+1) (d+2+g.1.val) (n+1) 0 0 g.2 (middle K) z
    (Address.number x.1) x.2.1 x.2.2

/-- The only entries whose values can vary with the requested address. -/
def active (g : Bank n d) (x : Vars n) : Prop :=
  (Address.number x.1 = g.1.val+1 ∧ x.2.2 = g.2) ∨
  (Address.number x.1 = d+2+g.1.val ∧ x.2.1 = g.2)

theorem unique {g h : Bank n d} {x : Vars n} (a : active g x) (b : active h x) :
    g = h := by
  rcases a with ⟨e,u⟩|⟨e,u⟩ <;> rcases b with ⟨f,v⟩|⟨f,v⟩
  · exact Prod.ext (Fin.ext (by omega)) (u.symm.trans v)
  · omega
  · omega
  · exact Prod.ext (Fin.ext (by omega)) (u.symm.trans v)

theorem inactive (K : Type) [Field K] {g : Bank n d} {x : Vars n} (h : ¬active g x) :
    Flat (input K g x) := by
  refine ⟨input K g x (0,0),fun z => ?_⟩
  unfold active at h
  unfold input route
  split
  · rfl
  split
  · rename_i eq
    simp [spike,show x.2.2 ≠ g.2 from fun hv => h (.inl ⟨eq,hv⟩)]
  split
  · rfl
  split
  · rename_i eq
    simp [spike,show x.2.1 ≠ g.2 from fun hv => h (.inr ⟨eq,hv⟩)]
  rfl

theorem fixed (K : Type) [Field K] (g : Bank n d) (x : Vars n) :
    ∃ v, ∀ z, (input K g x z).snd = v := by
  refine ⟨(input K g x (0,0)).snd,fun z => ?_⟩
  unfold input route
  split
  · rfl
  split
  · unfold spike
    split <;> split <;> rfl
  split
  · rfl
  split
  · unfold spike
    split <;> split <;> rfl
  rfl

theorem selects (K : Type) [Field K] (pos : 0 < d) :
    Selects (input K (n := n) (d := d)) := by
  intro x
  by_cases h : ∃ g : Bank n d, active g x
  · obtain ⟨g,hg⟩ := h
    exact ⟨g,fixed K g x,fun _ ne => inactive K (fun hh => ne (unique hh hg))⟩
  · exact ⟨(⟨0,pos⟩,0),fixed K _ x,fun j _ => inactive K (fun hj => h ⟨j,hj⟩)⟩

theorem read (K : Type) [Field K] (room : 2*d+1 ≤ n) (g : Bank n d) (z : PairAt n) :
    aeval (input K g) (squareEntry K n) z = middle K z.2 z.1 := by
  let w := route (g.1.val+1) (d+1) (d+2+g.1.val) (n+1) 0 0 g.2 (middle K) z
  have eq := map_walk (input K g) (Pi.evalAlgHom K _ z) Address.number w
    (fun _ _ _ => rfl) (slots n) 0 0
  rw [Address.numbering] at eq
  exact eq.trans (read_matrix (by omega) (by omega) (by omega) (by omega) _ _ _ _ _)

theorem lower {s : ℕ} (room : 2*d+1 ≤ n) (small : Formula (squareEntry K n) s) :
    d * (n+1)^3 ≤ 2*(s+1) := by
  by_cases pos : 0 < d
  · have : NeZero n := ⟨by omega⟩
    have h := diagonal_bound (selects K pos) small (fun g z => by
      rw [read K room]
      rfl)
    simp only [Bank,PairAt,State,Fintype.card_prod,Fintype.card_fin] at h
    convert h using 1
    ring
  · simp [show d = 0 by omega]

theorem quartic {s : ℕ} (small : Formula (squareEntry K n) s) :
    ((n-1)/2) * (n+1)^3 ≤ 2*(s+1) := by
  by_cases pos : n = 0
  · simp [pos]
  exact lower (by omega) small

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Quartic
