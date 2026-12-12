import DeltaCircuitAlgebraicComplexity.ValiantChain

/-! A finite obstruction independent of formula syntax. It must work
against a sum of groups, with a different ordered tree allowed in each
group. The obstruction itself is a hypothesis, not an axiom. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain
open Mixed

variable {I Q K : Type} [Field K]

open scoped Classical in
def target (K : Type) [Field K] (l : List I) (a b : Q) (e : I → Q × Q) : K :=
  if wires e l a b then 1 else 0

/-- The competing decoder for each occurrence in the list can be chosen
independently, even if the same shape is listed more than once. -/
structure Group (I Q K : Type) where
  tree : Profile I
  rules : Profile.Decoder (Var I Q) K tree

def Group.table (g : Group I Q K) (l : List I) (e : I → Q × Q) : K :=
  localSum g.tree l g.rules (pick e)

def Representable (K : Type) [Field K] (l : List I) (a b : Q) (h count : ℕ) : Prop :=
  ∃ gs : List (Group I Q K), gs.length ≤ count ∧
    (∀ g ∈ gs, AdmissibleGroup l h g.tree) ∧
    ∀ e, target K l a b e = (gs.map fun g => g.table l e).sum

def groupBound (d t : ℕ) := 2^(d*d) * (4*t+2)^(d-1)

variable [Fintype Q] [DecidableEq Q]

theorem of_formula (l : List I) (nd : l.Nodup) (pos : 0 < l.length) (a b : Q)
    {t : ℕ} (small : Formula (entry K l a b) (2^t)) :
    Representable K l a b (4*t+1) (groupBound l.length t) := by
  obtain ⟨gs, count, ok, all⟩ :=
    local_expansion (K := K) (σ := Var I Q) l nd pos t
  obtain ⟨f, eq⟩ := all _ small
  refine ⟨gs.map (fun s => ⟨s, f s⟩), by simpa [groupBound] using count, ?_, ?_⟩
  · intro g hg
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hg
    exact ok _ hs
  · intro e
    have h := eq (pick e) (pick_nodup l nd e)
    rw [coefficient K l nd a b e] at h
    rw [List.map_map]
    exact h

def sizeIndex (l : List I) (Q : Type) [Fintype Q] :=
  l.length * (Fintype.card Q * (Fintype.card Q * 7))

theorem of_universal (l : List I) (nd : l.Nodup) (pos : 0 < l.length) (a b : Q)
    {t s : ℕ} (small : Formula (Path.universal K (sizeIndex l Q)) s) (le : s ≤ 2^t) :
    Representable K l a b (4*t+1) (groupBound l.length t) := by
  obtain ⟨n, tr, cost⟩ := Path.project_formula (branch K l a b) small
  exact of_formula l nd pos a b ⟨n, tr, cost.trans le⟩

/-- It suffices to beat each polynomial budget at one finite instance.
No uniform machine for choosing that instance is required. -/
theorem separation_of_obstruction (K : Type) [Field K]
    (hard : ∀ A k : ℕ, ∃ (d q t : ℕ) (a b : Fin q),
      0 < d ∧ A * (sizeIndex (List.range d) (Fin q) + 1)^k ≤ 2^t ∧
      ¬ Representable K (List.range d) a b (4*t+1) (groupBound d t)) :
    VF K ⊂ VBP K := by
  apply (Path.separation_iff K).mpr
  rintro ⟨_, A, k, small⟩
  obtain ⟨d, q, t, a, b, pos, le, no⟩ := hard A k
  apply no
  have h := of_universal (K := K) (List.range d) List.nodup_range
    (by simpa using pos) a b (small _) le
  simpa only [List.length_range] using h

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain
