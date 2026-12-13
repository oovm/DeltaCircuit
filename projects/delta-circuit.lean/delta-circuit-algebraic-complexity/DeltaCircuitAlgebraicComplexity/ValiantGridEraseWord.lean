import DeltaCircuitAlgebraicComplexity.ValiantGridWordTarget

/-! Normalize a kernel vector and fix the opposite endpoint. The same
operation erases exactly one equality constraint and preserves all others. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {A I K : Type} [Field K] [Fintype A] {i : Fin d}

def eraseWord (i : Fin d) (v : A → K) (b : A) (f : Tensor (Arena d) A K) :
    Tensor (Arena d) A K :=
  evaluateAt (fun s a => if s = tipAt i false then b else a) (mixAt (tipAt i true) v f)

theorem erase_local (i : Fin d) (v : A → K) (b : A) (f : Tensor (Arena d) A K) :
    Locally (box f) (box (eraseWord i v b f)) :=
  (mix_local (tipAt i true) v f).comp
    (evaluate_local (fun s a => if s = tipAt i false then b else a) _)

theorem erase_sum (i : Fin d) (v : A → K) (b : A) (s : Finset I)
    (f : I → Tensor (Arena d) A K) :
    eraseWord i v b (∑ a ∈ s, f a) = ∑ a ∈ s, eraseWord i v b (f a) := by
  funext x
  simp only [eraseWord,mix_sum,evaluateAt,Finset.sum_apply]

theorem erase_target (s : Finset (Fin d)) (mem : i ∈ s) (v : A → K) (b : A) (vb : v b = 1) :
    eraseWord i v b (wordTarget K A s) = wordTarget K A (s.erase i) := by
  classical
  funext y
  let x := fun t => if t = tipAt i false then b else y t
  let w (a : A) := Function.update x (tipAt i true) a
  have eq (a : A) : (∀ e ∈ s, w a (tipAt e true) = w a (tipAt e false)) ↔
      a = b ∧ ∀ e ∈ s.erase i, y (tipAt e true) = y (tipAt e false) := by
    constructor
    · intro ok
      refine ⟨by simpa [w,x,tipAt] using ok i mem,?_⟩
      intro e he
      obtain ⟨ne,hs⟩ := Finset.mem_erase.mp he
      simpa [w,x,tipAt,ne] using ok e hs
    · rintro ⟨rfl,ok⟩ e he
      by_cases ne : e = i
      · subst e; simp [w,x,tipAt]
      simpa [w,x,tipAt,ne] using ok e (Finset.mem_erase.mpr ⟨ne,he⟩)
  change (∑ a, v a * wordTarget K A s (w a)) = _
  rw [Finset.sum_eq_single b]
  · simp [wordTarget,eq,vb]
  · intro a _ ne; simp [wordTarget,eq,ne]
  · simp

theorem erase_low (i : Fin d) (f : Tensor (Arena d) A K)
    (low : levelRank (isolateTip i) 1 (box f) < Fintype.card A) :
    ∃ (v : A → K) (b : A), v b = 1 ∧ eraseWord i v b f = 0 := by
  obtain ⟨v,b,vb,zero⟩ := cancel_site i f low
  refine ⟨v,b,vb,?_⟩
  rw [eraseWord,zero]
  rfl

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
