import DeltaCircuitAlgebraicComplexity.ValiantSweepSplit

/-! A pair of complementary local tests can agree on every lawful path
and nowhere else. This is a control for arguments about two terms alone,
not an additive expansion of the chain. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K : Type} [Field K] {d m n : ℕ} {c e : Side}

def insideTest (K : Type) [Field K] (c : Side) (z : Ports Q d) : K :=
  if ∀ i : Fin d, c i.val = c (i.val+1) → z.1 i = z.2 i then 1 else 0

theorem inside_one (K : Type) [Field K] (c : Side) (d : ℕ) :
    Separated (fun x y : Ports Q d => insideTest K c (join c x y)) 1 := by
  let ok := fun (b : Bool) (x : Ports Q d) =>
    ∀ i : Fin d, c i.val = b → c (i.val+1) = b → x.1 i = x.2 i
  let u := fun b (x : Ports Q d) => if ok b x then (1 : K) else 0
  have eq : (fun x y : Ports Q d => insideTest K c (join c x y)) =
      fun x y => u false x * u true y := by
    funext x y
    have iff : (∀ i : Fin d, c i.val = c (i.val+1) →
        (join c x y).1 i = (join c x y).2 i) ↔ ok false x ∧ ok true y := by
      constructor
      · intro h
        constructor <;> intro i l r <;> simpa [join,l,r] using h i (l.trans r.symm)
      · rintro ⟨l,r⟩ i same
        cases h : c i.val
        · have e := same.symm.trans h
          simpa [join,h,e] using l i h e
        · have e := same.symm.trans h
          simpa [join,h,e] using r i h e
    unfold insideTest u
    rw [if_congr iff rfl rfl]
    by_cases l : ok false x <;> by_cases r : ok true y <;> simp [l,r]
  rw [eq]
  exact Separated.single _ _

def front (m : ℕ) : Side := fun i => decide (min i m % 2 = 0)
def back (m : ℕ) : Side := fun i => decide ((i-m) % 2 = 0)

theorem two_halves (m : ℕ) :
    front m 0 = true ∧ m ≤ (boundary (front m) (2*m)).card ∧
      m ≤ (boundary (back m) (2*m)).card ∧
      ∀ i : Fin (2*m), front m i.val = front m (i.val+1) ∨
        back m i.val = back m (i.val+1) := by
  refine ⟨by simp [front],?_,?_,?_⟩
  · have sub : range m ⊆ boundary (front m) (2*m) := by
      intro i hi
      have lt := mem_range.mp hi
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      have odd : (i+1)%2 = 0 ↔ ¬ i%2 = 0 := by omega
      by_cases parity : i%2 = 0 <;>
        simp [front,min_eq_left lt.le,min_eq_left (show i+1 ≤ m from lt),odd,parity]
    simpa using card_le_card sub
  · have sub : Ico m (2*m) ⊆ boundary (back m) (2*m) := by
      intro i hi
      obtain ⟨ge,lt⟩ := mem_Ico.mp hi
      refine mem_filter.mpr ⟨mem_range.mpr lt,?_⟩
      have odd : (i+1-m)%2 = 0 ↔ ¬ (i-m)%2 = 0 := by omega
      by_cases parity : (i-m)%2 = 0 <;> simp [back,odd,parity]
    have le := card_le_card sub
    rw [Nat.card_Ico] at le
    omega
  · intro i
    by_cases lt : i.val < m
    · right
      simp [back,Nat.sub_eq_zero_of_le lt.le,Nat.sub_eq_zero_of_le lt]
    · left
      simp [front,min_eq_right (by omega : m ≤ i.val),min_eq_right (by omega : m ≤ i.val+1)]

theorem complementary (K : Type) [Field K]
    (cover : ∀ i : Fin d, c i.val = c (i.val+1) ∨ e i.val = e (i.val+1))
    (z : Ports Q d) :
    insideTest K c z * insideTest K e z = if z.1 = z.2 then 1 else 0 := by
  by_cases same : z.1 = z.2
  · simp [insideTest,same]
  obtain ⟨i,diff⟩ := Function.ne_iff.mp same
  rcases cover i with h | h
  · have no : ¬ ∀ j : Fin d, c j.val = c (j.val+1) → z.1 j = z.2 j := fun t => diff (t i h)
    simp only [insideTest,ite_eq_right no,zero_mul,ite_eq_right same]
  · have no : ¬ ∀ j : Fin d, e j.val = e (j.val+1) → z.1 j = z.2 j := fun t => diff (t i h)
    simp only [insideTest,ite_eq_right no,mul_zero,ite_eq_right same]

theorem complementary_gap (K : Type) [Field K] [Fintype Q] (a : Q) (m : ℕ) :
    ∃ (f g : Ports Q (2*m) → K) (c e : Side),
      m ≤ (boundary c (2*m)).card ∧ m ≤ (boundary e (2*m)).card ∧
      Separated (fun x y => f (join c x y)) 1 ∧
      Separated (fun x y => g (join e x y)) 1 ∧
      wrongPart (f * g) = 0 ∧
      ∀ r, Separated (fun x y => (f * g) (join c x y)) r → Fintype.card Q ^ m ≤ r := by
  obtain ⟨root,l,r,cover⟩ := two_halves m
  let f : Ports Q (2*m) → K := insideTest K (front m)
  let g : Ports Q (2*m) → K := insideTest K (back m)
  have eq (z : Ports Q (2*m)) : (f * g) z = if z.1 = z.2 then 1 else 0 :=
    complementary K cover z
  have zero (z) (off : Off z) : (f * g) z = 0 := (eq z).trans (ite_eq_right off)
  refine ⟨f,g,front m,back m,l,r,inside_one K _ _,inside_one K _ _,?_,?_⟩
  · funext z
    by_cases off : Off z
    · exact (ite_eq_left off).trans (zero z off)
    · exact ite_eq_right off
  · intro k low
    have all : live line (f * g) = univ := by
      refine eq_univ_of_forall fun x => mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [eq,ite_eq_left (show (line x).1 = (line x).2 from rfl)]
      exact one_ne_zero
    have le := one_diagonal a root l low zero
    rw [all,card_univ,Fintype.card_fun,Fintype.card_fin,show 2*m-m = m by omega,
      two_mul,pow_add] at le
    let _ : Nonempty Q := ⟨a⟩
    exact Nat.le_of_mul_le_mul_right le (pow_pos Fintype.card_pos _)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
