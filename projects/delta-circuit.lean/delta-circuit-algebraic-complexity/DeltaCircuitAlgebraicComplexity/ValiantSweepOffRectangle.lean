import DeltaCircuitAlgebraicComplexity.ValiantSweepRectangleFill

/-! The blank positions of the cut table are the legal splices.
A completion must descend to ports, even for redundant matrix indices. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

variable {Q K : Type} [Field K] {d r n : ℕ} {c : Side} {f : Ports Q d → K}

theorem legal_corners (Q : Type) (d : ℕ) (c : Side) :
    ClosedHoles (fun x y : Ports Q d => Off (join c x y)) := by
  intro x u y v xv uv uy bad
  have l : (join c x v).1 = (join c x v).2 := not_not.mp xv
  have m : (join c u v).1 = (join c u v).2 := not_not.mp uv
  have h : (join c u y).1 = (join c u y).2 := not_not.mp uy
  apply bad
  funext i
  have p := congrFun l i
  have q := congrFun m i
  have t := congrFun h i
  cases e : c i.val <;> cases e' : c (i.val+1) <;>
    simp [join,e,e'] at p q t ⊢ <;> grind

theorem descend_table (b : Ports Q d) {H : Ports Q d → Ports Q d → K}
    (cost : Separated H r) (ok : ∀ x y, Off (join c x y) → H x y = f (join c x y)) :
    ∃ h : Ports Q d → K, (∀ z, Off z → h z = f z) ∧
      Separated (fun x y => h (join c x y)) r := by
  let L := fun x => join c x b
  let T := fun y => join c b y
  have glue (x y) : join c (L x) (T y) = join c x y := by
    apply Prod.ext <;> funext i
    · cases e : c i.val <;> simp [L,T,join,e]
    · cases e : c (i.val+1) <;> simp [L,T,join,e]
  have proj (x y) : L (join c x y) = L x ∧ T (join c x y) = T y := by
    constructor <;> apply Prod.ext <;> funext i <;>
      cases e : c i.val <;> cases e' : c (i.val+1) <;> simp [L,T,join,e,e']
  refine ⟨fun z => H (L z) (T z),?_,?_⟩
  · intro z off
    have same : join c (L z) (T z) = z := by rw [glue]; ext i <;> simp [join]
    simpa only [same] using ok (L z) (T z) (by rwa [same])
  · obtain ⟨I,inst,u,v,card,eq⟩ := cost
    refine ⟨I,inst,fun i x => u i (L x),fun i y => v i (T y),card,?_⟩
    intro x y
    dsimp only
    rw [(proj x y).1,(proj x y).2,eq]

def BoxHigh {X Y : Type} (F : X → Y → K) (n : ℕ) : Prop :=
  ∀ r, Separated F r → n < r

def OffBox (f : Ports Q d → K) (c : Side) (n : ℕ) : Prop :=
  ∃ L T : Ports Q d → Prop, (∀ x y, L x → T y → Off (join c x y)) ∧
    BoxHigh (masked L T (fun x y => f (join c x y))) n

theorem unfillable_rectangle (b : Ports Q d) (hard : Unfillable f c (n*(n+2))) :
    OffBox f c n := by
  by_contra no
  have limit : RectangleLimit (fun x y => Off (join c x y)) (fun x y => f (join c x y)) n := by
    intro L T allowed
    by_contra miss
    exact no ⟨L,T,allowed,fun r cost => lt_of_not_ge (fun le => miss ⟨r,le,cost⟩)⟩
  obtain ⟨H,r,le,cost,ok⟩ := rectangle_fill (legal_corners Q d c) limit
  obtain ⟨h,same,sep⟩ := descend_table b cost ok
  exact le.not_gt (hard h same r sep)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
