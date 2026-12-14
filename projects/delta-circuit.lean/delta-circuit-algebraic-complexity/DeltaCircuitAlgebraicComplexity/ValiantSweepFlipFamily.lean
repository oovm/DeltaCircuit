import DeltaCircuitAlgebraicComplexity.ValiantSweepProbeFreeze

/-! All XOR combinations of selected switches. Freezing either side
removes one switch, without increasing the cost of any summand. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {Q K : Type} [Field K] {d n : ℕ} {c e v : Side} {f : Ports Q d → K}

def FlipFamily (c : Side) : List Side → Side → Prop
  | [], v => v = c
  | e :: es, v => ∃ u, FlipFamily c es u ∧ (v = u ∨ v = turnCut u e)

theorem flip_base (c : Side) (es : List Side) : FlipFamily c es c := by
  induction es with
  | nil => exact rfl
  | cons e es ih => exact ⟨c,ih,.inl rfl⟩

theorem flip_member {es : List Side} (c : Side) (he : e ∈ es) :
    FlipFamily c es (turnCut c e) := by
  induction es with
  | nil => simp at he
  | cons u es ih =>
    rcases List.mem_cons.mp he with rfl | tail
    · exact ⟨c,flip_base _ _,.inr rfl⟩
    exact ⟨_,ih tail,.inl rfl⟩

theorem freeze_read (low : Readable v n f) (b : Ports Q d)
    (dir : v = c ∨ v = turnCut c e) :
    Readable c n (fun x => f (join e x b)) ∧ Readable c n (fun y => f (join e b y)) := by
  obtain ⟨r,le,rep⟩ := low
  rcases dir with rfl | rfl
  · have h := frozen (f := f) (c := v) rep e b
    exact ⟨⟨r,le,h.2⟩,⟨r,le,h.1⟩⟩
  have same : join c b b = b := by ext i <;> simp [join]
  have turned := turned_recut rep
  have row := pull_table turned (fun x => (x,b)) (fun y => (b,y))
  have col := pull_swap turned (fun y => (b,y)) (fun x => (x,b))
  constructor
  · refine ⟨r,le,?_⟩
    convert row using 1
    funext x y
    simp only [recutTable,cutTable,flip,← commute_mix c e,same]
  · refine ⟨r,le,?_⟩
    convert col using 1
    funext x y
    simp only [recutTable,cutTable,flip,← commute_mix c e,same]

def SomeReading (c : Side) (es : List Side) (n : ℕ) (f : Ports Q d → K) :=
  ∃ v, FlipFamily c es v ∧ Readable v n f

theorem freeze_family {es : List Side} (low : SomeReading c (e :: es) n f) (b : Ports Q d) :
    SomeReading c es n (fun x => f (join e x b)) ∧
    SomeReading c es n (fun y => f (join e b y)) := by
  obtain ⟨v,mem,read⟩ := low
  obtain ⟨u,hu,dir⟩ := (show ∃ u, FlipFamily c es u ∧ (v = u ∨ v = turnCut u e) from mem)
  have both := freeze_read read b dir
  exact ⟨⟨u,hu,both.1⟩,⟨u,hu,both.2⟩⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
