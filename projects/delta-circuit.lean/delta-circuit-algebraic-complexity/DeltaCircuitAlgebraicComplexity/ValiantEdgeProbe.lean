import DeltaCircuitAlgebraicComplexity.ValiantBlockCut

/-! Split the two ends of every active edge independently. A product
chooses its own cut of the slots. Each port read on the wrong side
costs a single state, including when both ports of one edge disagree. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.EdgeProbe
open Mixed Profile Finset
open scoped Classical

variable {Q K : Type} [Field K] {E : Finset ℕ} {d : ℕ} {o c : ℕ → Bool}

abbrev Word (Q : Type) (E : Finset ℕ) := ↥E → Q

/-- The port at slot i uses side o i, the port at i+1 the opposite side. -/
def port (a : Q) (x y : Word Q E) (i : ℕ) (side : Bool) : Q :=
  if h : i ∈ E then (if side then y else x) ⟨i,h⟩ else a

def read (a b : Q) (o : ℕ → Bool) (x y : Word Q E) (i : ℕ) : Q × Q :=
  (port a x y i (o i), if i = 0 then b else port a x y (i-1) (!(o (i-1))))

theorem identity (K : Type) [Field K] (a b : Q) (inRange : E ⊆ range d)
    (o : ℕ → Bool) (x y : Word Q E) :
    target K (List.range (d+1)) a b (read a b o x y) = if x = y then 1 else 0 := by
  have bound : d ∉ E := fun m => (Nat.lt_irrefl d) (mem_range.mp (inRange m))
  have iff : wires (read a b o x y) (List.range (d+1)) a b ↔ x = y := by
    rw [wires_range]
    constructor
    · rintro ⟨_,_,links⟩
      funext ⟨i,h⟩
      have he := links i (mem_range.mp (inRange h))
      cases ho : o i <;> simp [read,port,h,ho] at he <;> first | exact he | exact he.symm
    · rintro rfl
      simp [read,port,bound]
  simp [target,iff]

def rowLeaks (E : Finset ℕ) (o c : ℕ → Bool) :=
  E.filter (fun i => (if o i then c (i+1) else c i) = true)

def colLeaks (E : Finset ℕ) (o c : ℕ → Bool) :=
  E.filter (fun i => (if o i then c i else c (i+1)) = false)

def loss (E : Finset ℕ) (o c : ℕ → Bool) :=
  (rowLeaks E o c).card + (colLeaks E o c).card

def restrict (x : Word Q E) (S : Finset ℕ) (h : S ⊆ E) : Word Q S :=
  fun i => x ⟨i,h i.property⟩

def sendRow (o c : ℕ → Bool) (x : Word Q E) : Word Q (rowLeaks E o c) :=
  restrict x _ (filter_subset _ _)

def sendCol (o c : ℕ → Bool) (y : Word Q E) : Word Q (colLeaks E o c) :=
  restrict y _ (filter_subset _ _)

def pad (a : Q) {S : Finset ℕ} (v : Word Q S) : Word Q E :=
  fun i => if h : i.val ∈ S then v ⟨i,h⟩ else a

/-- The receiver of the row message can reconstruct every slot on the
column side, and the receiver of the column message every row slot. -/
def recover (a b : Q) (o c : ℕ → Bool) (u : Word Q (rowLeaks E o c))
    (v : Word Q (colLeaks E o c)) (x y : Word Q E) (i : ℕ) :=
  if c i then read a b o (pad a u) y i else read a b o x (pad a v) i

theorem recovered (a b : Q) (o c : ℕ → Bool) (x y : Word Q E) :
    recover a b o c (sendRow o c x) (sendCol o c y) x y = read a b o x y := by
  funext i
  apply Prod.ext
  · by_cases h : i ∈ E <;> cases hc : c i <;> cases ho : o i <;>
      simp [recover,read,port,h,hc,ho,pad,sendRow,sendCol,restrict,rowLeaks,colLeaks]
  · cases i with
    | zero => simp [recover,read,apply_ite Prod.snd]
    | succ i =>
      by_cases h : i ∈ E <;> cases hc : c (i+1) <;> cases ho : o i <;>
        simp [recover,read,port,h,hc,ho,pad,sendRow,sendCol,restrict,rowLeaks,colLeaks]

variable {l : List (List ℕ)} {f : (ℕ → Var ℕ Q) → K}

/-- Fixing the two messages gives a product of a row function and a column function. -/
theorem transcript (a b : Q) (hf : Factored l f) (ok : BlockCut.Respects c l)
    (u : Word Q (rowLeaks E o c)) (v : Word Q (colLeaks E o c)) :
    Separated (fun x y => f (pick (recover a b o c u v x y))) 1 := by
  have hp : Local c (fun x y => pick (recover a b o c u v x y)) := by
    intro i
    constructor <;> intro h x y z <;> simp [pick,recover,h]
  exact BlockCut.product hp (fun _ => a) (fun _ => a) hf ok

variable [Fintype Q]

theorem coded {X Y U V : Type} [Fintype U] [Fintype V]
    {g : U → V → X → Y → K} (r : X → U) (s : Y → V)
    (h : ∀ u v, Separated (g u v) 1) :
    Separated (fun x y => g (r x) (s y) x y) (Fintype.card U * Fintype.card V) := by
  have one (u : U) (v : V) : ∃ p : X → K, ∃ q : Y → K, ∀ x y, g u v x y = p x * q y := by
    obtain ⟨A,iA,p,q,card,eq⟩ := h u v
    obtain ⟨t,all⟩ := Fintype.card_eq_one_iff.mp card
    refine ⟨p t,q t,fun x y => ?_⟩
    rw [eq,Finset.sum_eq_single t]
    · intro j _ ne
      exact (ne (all j)).elim
    · simp
  choose p q eq using one
  refine ⟨U × V,inferInstance,fun z x => if z.1 = r x then p z.1 z.2 x else 0,
    fun z y => if z.2 = s y then q z.1 z.2 y else 0,Fintype.card_prod _ _,?_⟩
  intro x y
  rw [Finset.sum_eq_single (r x,s y)]
  · simp [eq]
  · rintro ⟨u,v⟩ _ ne
    by_cases hr : u = r x
    · have hs : v ≠ s y := fun h => ne (Prod.ext hr h)
      simp [hs]
    · simp [hr]
  · simp

theorem charged (a b : Q) (o : ℕ → Bool) (E : Finset ℕ)
    (hf : Factored l f) (ok : BlockCut.Respects c l) :
    Separated (fun x y : Word Q E => f (pick (read a b o x y)))
      (Fintype.card Q ^ loss E o c) := by
  have h := coded (g := fun u v x y => f (pick (recover a b o c u v x y)))
    (sendRow (E := E) o c) (sendCol o c) (transcript a b hf ok)
  simpa only [recovered,loss,pow_add,Word,Fintype.card_fun,Fintype.card_coe] using h

theorem many {J : Type} [Fintype J] (a b : Q) (inRange : E ⊆ range d) (o : ℕ → Bool)
    (blocks : J → List (List ℕ)) (terms : J → (ℕ → Var ℕ Q) → K)
    (cuts : J → ℕ → Bool) (locality : ∀ j, Factored (blocks j) (terms j))
    (ok : ∀ j, BlockCut.Respects (cuts j) (blocks j))
    (eq : ∀ z, target K (List.range (d+1)) a b z = ∑ j, terms j (pick z)) :
    Fintype.card Q ^ E.card ≤ ∑ j, Fintype.card Q ^ loss E o (cuts j) := by
  let M := fun j (x y : Word Q E) => terms j (pick (read a b o x y))
  have sep (s : Finset J) : Separated (fun x y => ∑ j ∈ s, M j x y)
      (∑ j ∈ s, Fintype.card Q ^ loss E o (cuts j)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Separated.zero (X := Word Q E) (Y := Word Q E) (K := K))
    | @insert j s hj ih =>
      simp only [sum_insert hj]
      exact (charged a b o E (locality j) (ok j)).add ih
  have le := (sep univ).rank_le
  have id : Matrix.of (fun x y => ∑ j, M j x y) = (1 : Matrix (Word Q E) (Word Q E) K) := by
    ext x y
    rw [Matrix.of_apply,Matrix.one_apply]
    exact (eq (read a b o x y)).symm.trans (identity K a b inRange o x y)
  rw [id,Matrix.rank_one] at le
  simpa [Word,Fintype.card_fun] using le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.EdgeProbe
