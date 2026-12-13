import DeltaCircuitAlgebraicComplexity.ValiantGridLiveRowBudget

/-! An endpoint word has a common family of local shifts. Each input letter
has exactly one shift to any prescribed word, without division by the orbit size. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k n r : ℕ} {K A J : Type} [Field K] [Fintype A] [Fintype J]
  {e : Fin d} {z w : Format (Arena d) K}
  {x : Tensor (Arena d) A K} {f : Fin k → Tensor (Arena d) A K}
  {p q B : ℝ}

structure WordOrbit (e : Fin d) (z : Format (Arena d) K) (J : Type)
    (read : z.alphabet → J) (F : J → Arena d → z.alphabet → z.alphabet) : Prop where
  sync : ∀ y, z.data y ≠ 0 → read (y (tipAt e true)) = read (y (tipAt e false))
  fix : ∀ j, evaluateAt (F j) z.data = z.data
  unique : ∀ s a b, ∃! j, read (F j (tipAt e s) a) = b

omit [Fintype J] in
theorem WordOrbit.prepend {read : w.alphabet → J}
    {G : J → Arena d → w.alphabet → w.alphabet} (h : WordOrbit e w J read G)
    (head : z.alphabet → Bool) (F : Arena d → z.alphabet → z.alphabet)
    (sync : ∀ y, z.data y ≠ 0 → head (y (tipAt e true)) = head (y (tipAt e false)))
    (toggle : ∀ s a, head (F (tipAt e s) a) = !(head a))
    (fix : evaluateAt F z.data = z.data) :
    WordOrbit e (z.pair w) (Bool × J) (fun a => (head a.1,read a.2))
      (fun j i a => (if j.1 then F i a.1 else a.1,G j.2 i a.2)) := by
  constructor
  · intro y ne
    exact Prod.ext (sync _ (left_ne_zero_of_mul ne)) (h.sync _ (right_ne_zero_of_mul ne))
  · rintro ⟨b,j⟩
    funext y
    let v := fun i => (y i).1
    let u := fun i => (y i).2
    have eq : z.data (fun i => if b then F i (v i) else v i) = z.data v := by
      cases b
      · rfl
      · exact congrFun fix v
    exact congrArg₂ (· * ·) eq (congrFun (h.fix j) u)
  · rintro s a ⟨b,t⟩
    obtain ⟨j,hj,uniq⟩ := h.unique s a.2 t
    have first : ∃! u : Bool, head (if u then F (tipAt e s) a.1 else a.1) = b := by
      by_cases eq : head a.1 = b
      · refine ⟨false,eq,?_⟩
        intro u hu
        cases u
        · rfl
        · simp [toggle,eq] at hu
      · refine ⟨true,?_,?_⟩
        · simp only [↓reduceIte,toggle]
          cases b <;> cases hp : head a.1 <;> simp_all
        · intro u hu
          cases u
          · exact (eq hu).elim
          · rfl
    obtain ⟨u,hu,only⟩ := first
    refine ⟨(u,j),Prod.ext hu hj,?_⟩
    rintro ⟨v,l⟩ hl
    exact Prod.ext (only v (congrArg Prod.fst hl)) (uniq l (congrArg Prod.snd hl))

omit [Fintype J] in
theorem pair_word_count (z w : Format (Arena d) K) (s : Arena d)
    (head : z.alphabet → Bool) (read : w.alphabet → J) [DecidableEq J]
    (inj : ∀ a ∈ letters z s, ∀ a' ∈ letters z s, head a = head a' → a = a')
    (b : Bool × J) :
    ((letters (z.pair w) s).filter fun a => (head a.1,read a.2) = b).card ≤
      ((letters w s).filter fun a => read a = b.2).card := by
  classical
  have both (a : (z.pair w).alphabet) (h : a ∈ letters (z.pair w) s) :
      a.1 ∈ letters z s ∧ a.2 ∈ letters w s := by
    obtain ⟨y,hy,rfl⟩ := mem_letters.mp h
    change z.data (fun i => (y i).1) * w.data (fun i => (y i).2) ≠ 0 at hy
    exact ⟨mem_letters.mpr ⟨_,left_ne_zero_of_mul hy,rfl⟩,
      mem_letters.mpr ⟨_,right_ne_zero_of_mul hy,rfl⟩⟩
  apply Finset.card_le_card_of_injOn (fun a : (z.pair w).alphabet => a.2)
  · intro a ha
    obtain ⟨m,r⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨(both a m).2,congrArg Prod.snd r⟩
  · intro a ha a' ha' eq
    obtain ⟨ma,ra⟩ := Finset.mem_filter.mp ha
    obtain ⟨ma',ra'⟩ := Finset.mem_filter.mp ha'
    exact Prod.ext (inj _ (both a ma).1 _ (both a' ma').1
      (congrArg Prod.fst (ra.trans ra'.symm))) eq

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
