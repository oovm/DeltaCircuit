import DeltaCircuitAlgebraicComplexity.ValiantSweepFlipFormula

/-! A cut at a node determines which child controls a position.
The leaves can choose their orientations independently. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live
open scoped Classical

inductive ChoiceTree where
  | leaf
  | fork (e : Side) (left right : ChoiceTree)

namespace ChoiceTree

def leaves : ChoiceTree → ℕ
  | leaf => 1
  | fork _ l r => l.leaves + r.leaves

def accepts (P : Side → Prop) : ChoiceTree → Prop
  | leaf => True
  | fork e l r => P e ∧ accepts P l ∧ accepts P r

def directions (c : Side) : ChoiceTree → Side → Prop
  | leaf, v => v = c ∨ v = (fun i => !(c i))
  | fork e l r, v => ∃ u w, directions c l u ∧ directions c r w ∧
      v = fun i => if e i then w i else u i

theorem base (c : Side) (T : ChoiceTree) : directions c T c := by
  induction T with
  | leaf => exact .inl rfl
  | fork e l r hl hr => exact ⟨c,c,hl,hr,by funext i; simp⟩

def uniform : List Side → ChoiceTree
  | [] => leaf
  | e :: es => fork e (uniform es) (uniform es)

theorem uniform_size (es : List Side) : (uniform es).leaves = 2 ^ es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [uniform,leaves,ih,List.length_cons,pow_succ,mul_two]

theorem uniform_accepts {P : Side → Prop} {es : List Side} (h : ∀ e ∈ es, P e) :
    accepts P (uniform es) := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    have tail := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    exact ⟨h e (List.mem_cons_self ..),tail,tail⟩

theorem uniform_boolean (c : Side) (es : List Side) (b : List Bool → Bool) :
    directions c (uniform es) (fun i => c i ^^ b (es.map (fun e => e i))) := by
  induction es generalizing b with
  | nil =>
    cases h : b [] with
    | false => exact .inl (by funext i; simp [h])
    | true => exact .inr (by funext i; simp [h])
  | cons e es ih =>
    refine ⟨_,_,ih (fun s => b (false :: s)),ih (fun s => b (true :: s)),?_⟩
    funext i
    cases h : e i <;> simp [h]

variable {Q K : Type} [Field K] {d n : ℕ} {c e u v : Side} {f : Ports Q d → K}

theorem leaf_read (low : Readable v n f) (hv : directions c leaf v) : Readable c n f := by
  rcases hv with rfl | rfl
  · exact low
  obtain ⟨r,le,rep⟩ := low
  refine ⟨r,le,?_⟩
  convert pull_swap rep id id using 1
  funext x y
  have same : join (fun i => !(c i)) y x = join c x y := by
    apply Prod.ext <;> funext i
    · cases h : c i.val <;> simp [join,h]
    · cases h : c (i.val+1) <;> simp [join,h]
  exact congrArg f same.symm

theorem branch_read (e u v : Side) (b : Ports Q d)
    (low : Readable (fun i => if e i then v i else u i) n f) :
    Readable u n (fun x => f (join e x b)) ∧ Readable v n (fun y => f (join e b y)) := by
  obtain ⟨r,le,rep⟩ := low
  let w := fun i => if e i then v i else u i
  have mix (x y z t : Ports Q d) :
      join w (join e x z) (join e y t) = join e (join u x y) (join v z t) := by
    apply Prod.ext <;> funext i
    · cases h : e i.val <;> simp [join,w,h]
    · cases h : e (i.val+1) <;> simp [join,w,h]
  have same (a : Side) : join a b b = b := by ext i <;> simp [join]
  constructor
  · refine ⟨r,le,?_⟩
    convert pull_table rep (fun x => join e x b) (fun y => join e y b) using 1
    funext x y
    exact congrArg f ((mix x y b b).trans (by rw [same])).symm
  · refine ⟨r,le,?_⟩
    convert pull_table rep (join e b) (join e b) using 1
    funext x y
    exact congrArg f ((mix b b x y).trans (by rw [same])).symm

end ChoiceTree
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
