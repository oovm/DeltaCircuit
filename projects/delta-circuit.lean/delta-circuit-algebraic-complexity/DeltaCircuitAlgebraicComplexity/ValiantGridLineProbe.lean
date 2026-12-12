import DeltaCircuitAlgebraicComplexity.ValiantGridTiledProbe

/-! An oriented wire contributes a two by two identity. On a cut
that keeps both ends together, one missing label compensates for rank one. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {d : ℕ} {K : Type} [Field K]

def tipAt (e : Fin d) (s : Bool) : Arena d := .inr (e,s)

def onLine (e : Fin d) (s : Bool) (i : Arena d) :=
  i = tipAt e s ∨ i = tipAt e (!s)

def readLine (e : Fin d) (s a b : Bool) (i : Arena d) : Bool :=
  if i = tipAt e s then a else if i = tipAt e (!s) then b else false

theorem demand_array (K : Type) [Field K] (e : Fin d) (s : Bool) :
    (demand K e).data = array K (share false (onLine e s)) := by
  change array K (share false (Idle.image (place 0) (fun i : Site d =>
    i = .inr (e,false) ∨ i = .inr (e,true)))) = _
  apply congrArg (array K)
  apply congrArg (share false)
  funext i
  rcases i with ⟨i,v⟩ | p
  · simp [Idle.image,place,onLine,tipAt]
    split <;> simp
  · cases s <;> simp [Idle.image,place,onLine,tipAt,or_comm]

theorem sample_line (K : Type) [Field K] (e : Fin d) (s : Bool) :
    sampled (readLine e s) (demand K e).data = 1 := by
  classical
  rw [demand_array K e s]
  have agree (u a b : Bool) : share false (onLine e s) u = readLine e s a b ↔ u = a ∧ u = b := by
    constructor
    · intro eq
      have l := congrFun eq (tipAt e s)
      have r := congrFun eq (tipAt e (!s))
      cases s <;> simp [readLine,share,onLine,tipAt] at l r <;> exact ⟨l,r⟩
    · rintro ⟨rfl,rfl⟩
      funext i
      by_cases h : i = tipAt e s <;> simp [share,readLine,onLine,h]
  ext a b
  simp only [sampled,Matrix.of_apply,array,agree,Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro u _ ne
    simp [ne]
  · simp

theorem tiled_line (K : Type) [Field K] (e : Fin d) (s : Bool) (h : Arena d → ℝ) (t : ℝ)
    (ordered : h (tipAt e (!s)) < t → h (tipAt e s) < t) :
    Tiled (demand K e) (readLine e s) h t := by
  let cut := Equiv.sumCompl fun i => h i < t
  have localRank (same : h (tipAt e s) < t ↔ h (tipAt e (!s)) < t) :
      levelRank h t (demand K e) ≤ 1 := by
    change Cut.value (A := Bool) cut (demand K e).data ≤ 1
    rw [demand_array K e s]
    apply Cut.share_local_le
    rintro ⟨⟨l,hl⟩,⟨r,hr⟩⟩
    have a : h (tipAt e s) < t := by
      change l.val = _ ∨ l.val = _ at hl
      rcases hl with eq | eq
      · exact eq ▸ l.property
      · exact same.mpr (eq ▸ l.property)
    apply r.property
    change r.val = _ ∨ r.val = _ at hr
    rcases hr with eq | eq
    · exact eq.symm ▸ a
    · exact eq.symm ▸ same.mp a
  by_cases right : h (tipAt e (!s)) < t
  · refine ⟨Unit,Bool,inferInstance,inferInstance,fun _ => (),id,readLine e s,
      fun _ _ _ => false,?_,fun _ _ _ _ => rfl,?_⟩
    · simpa using localRank ⟨fun _ => right,ordered⟩
    · intro i j a ha
      have l : a ≠ tipAt e s := fun eq => ha (eq.symm ▸ ordered right)
      have r : a ≠ tipAt e (!s) := fun eq => ha (eq.symm ▸ right)
      simp [readLine,l,r]
      rfl
  by_cases left : h (tipAt e s) < t
  · refine ⟨Unit,Unit,inferInstance,inferInstance,fun _ => (),fun _ => (),
      fun i _ => readLine e s i false,fun _ j => readLine e s false j,?_,?_,?_⟩
    · simp only [Fintype.card_unit,one_mul]
      change Cut.value (A := Bool) cut (demand K e).data ≤ _
      rw [demand_array K e s]
      exact Cut.word_le _ _ _
    · intro i j a ha
      have r : a ≠ tipAt e (!s) := fun eq => right (eq ▸ ha)
      simp [readLine,r]
      rfl
    · intro i j a ha
      have l : a ≠ tipAt e s := fun eq => ha (eq.symm ▸ left)
      simp [readLine,l]
      rfl
  · refine ⟨Bool,Unit,inferInstance,inferInstance,id,fun _ => (),fun _ _ _ => false,
      readLine e s,?_,?_,fun _ _ _ _ => rfl⟩
    · simpa using localRank ⟨fun a => (left a).elim,ordered⟩
    · intro i j a ha
      have l : a ≠ tipAt e s := fun eq => left (eq ▸ ha)
      have r : a ≠ tipAt e (!s) := fun eq => right (eq ▸ ha)
      simp [readLine,l,r]
      rfl

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
