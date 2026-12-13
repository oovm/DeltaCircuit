import DeltaCircuitAlgebraicComplexity.ValiantGridLabelProbe

/-! A live bit needs one, two or four rectangles depending on which
of its two endpoints occur on the wrong side. A pinned bit needs just one. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {d : ℕ} {K : Type} [Field K] {y : Format (Arena d) K}

def wireLabels (e : Fin d) (b : Bool) : LabelCount d := fun h t =>
  (if h (tipAt e b) < t then 1 else 2) * (if h (tipAt e (!b)) < t then 2 else 1)

theorem wire_labels (e : Fin d) (b : Bool) (h : Arena d → ℝ) (t : ℝ) :
    Labels (readLine e b) h t (wireLabels e b h t) := by
  have row (r : ¬h (tipAt e (!b)) < t) (i j : Bool) (a : Arena d) (ha : h a < t) :
      readLine e b i j a = readLine e b i false a := by
    have ne : a ≠ tipAt e (!b) := fun eq => r (eq ▸ ha)
    simp [readLine,ne]
  have col (l : h (tipAt e b) < t) (i j : Bool) (a : Arena d) (ha : ¬h a < t) :
      readLine e b i j a = readLine e b false j a := by
    have ne : a ≠ tipAt e b := fun eq => ha (eq.symm ▸ l)
    simp [readLine,ne]
  by_cases l : h (tipAt e b) < t
  · by_cases r : h (tipAt e (!b)) < t
    · exact ⟨Unit,Bool,inferInstance,inferInstance,fun _ => (),id,
        readLine e b,fun _ j => readLine e b false j,by simp [wireLabels,l,r],
        fun _ _ _ _ => rfl,col l⟩
    · exact ⟨Unit,Unit,inferInstance,inferInstance,fun _ => (),fun _ => (),
        fun i _ => readLine e b i false,fun _ j => readLine e b false j,
        by simp [wireLabels,l,r],row r,col l⟩
  · by_cases r : h (tipAt e (!b)) < t
    · exact ⟨Bool,Bool,inferInstance,inferInstance,id,id,readLine e b,readLine e b,
        by simp [wireLabels,l,r],fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
    · exact ⟨Bool,Unit,inferInstance,inferInstance,id,fun _ => (),
        fun i _ => readLine e b i false,readLine e b,by simp [wireLabels,l,r],
        row r,fun _ _ _ _ => rfl⟩

theorem label_wire (K : Type) [Field K] (e : Fin d) (b : Bool) :
    LabelProbe (demand K e) 2 (wireLabels e b) :=
  ⟨Bool,inferInstance,readLine e b,
    (congrArg Matrix.rank (sample_line K e b)).trans (rank_one.trans Fintype.card_bool),
    wire_labels e b⟩

theorem LabelProbe.point (w : Arena d → y.alphabet) (one : y.data w = 1) :
    LabelProbe y 1 1 := by
  let a := fun (_ _ : Unit) => w
  have eq : sampled a y.data = (1 : Matrix Unit Unit K) := by
    ext i j
    rw [Matrix.one_apply,ite_eq_left (Subsingleton.elim i j)]
    exact one
  refine ⟨Unit,inferInstance,a,by rw [eq,rank_one,Fintype.card_unit],fun h t => ?_⟩
  exact ⟨Unit,Unit,inferInstance,inferInstance,id,id,a,a,by simp,
    fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem label_pin (K : Type) [Field K] (e : Fin d) : LabelProbe (demand K e) 1 1 := by
  apply LabelProbe.point (readLine e false false false)
  have q := congrArg (fun M : Matrix Bool Bool K => M false false) (sample_line K e false)
  exact q.trans (Matrix.one_apply_eq _)

theorem label_unit (d : ℕ) (K : Type) [Field K] :
    LabelProbe (oneBox (Arena d) K) 1 1 :=
  .point (fun _ => ()) rfl

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
