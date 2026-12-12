import DeltaCircuitAlgebraicComplexity.ValiantMixedResponse

/-! The first product at which the probes split. The list at distance j
is shared by all coefficient queries. Its entries carry only the scalar
accumulated above that product, never any chosen slot coordinates. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Mixed
open MvPolynomial

variable {K σ I : Type} [Field K]

structure Gate (σ K : Type) [Field K] where
  weight : K
  left : MvPolynomial σ K
  right : MvPolynomial σ K

abbrev Levels (σ K : Type) [Field K] := ℕ → List (Gate σ K)

def value (x : I → σ) (l : List I) (g : Gate σ K) : K :=
  g.weight * cross x l g.left g.right

def observe (x : I → σ) (l : List I) (f : Levels σ K) (h : ℕ) : K :=
  ∑ j ∈ Finset.range h, ((f j).map (value x l)).sum

structure Valid (f : Levels σ K) (h : ℕ) : Prop where
  count : ∀ j, (f j).length ≤ 2^j
  children : ∀ j, j < h → ∀ g ∈ f j,
    Depth g.left (h-(j+1)) ∧ Depth g.right (h-(j+1))

def scaleGate (a : K) (g : Gate σ K) : Gate σ K := {g with weight := a*g.weight}

def join (r : List (Gate σ K)) (a b : K) (f g : Levels σ K) : Levels σ K
  | 0 => r
  | j+1 => (f j).map (scaleGate a) ++ (g j).map (scaleGate b)

theorem Valid.joined {h : ℕ} {f g : Levels σ K} (hf : Valid f h) (hg : Valid g h)
    (r : List (Gate σ K)) (a b : K) (hr : r.length ≤ 1)
    (hd : ∀ z ∈ r, Depth z.left h ∧ Depth z.right h) :
    Valid (join r a b f g) (h+1) := by
  constructor
  · rintro (_ | j)
    · exact hr
    · simp only [join, List.length_append, List.length_map, pow_succ]
      have := hf.count j
      have := hg.count j
      omega
  · rintro (_ | j) le z mem
    · simpa using hd z mem
    · simp only [join, List.mem_append, List.mem_map] at mem
      rw [show h+1-(j+1+1) = h-(j+1) by omega]
      rcases mem with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact hf.children j (by omega) y hy
      · exact hg.children j (by omega) y hy

theorem observe_join (x : I → σ) (l : List I) (h : ℕ) (r : List (Gate σ K))
    (a b : K) (f g : Levels σ K) :
    observe x l (join r a b f g) (h+1) =
      (r.map (value x l)).sum + (a * observe x l f h + b * observe x l g h) := by
  have scale (c : K) (s : List (Gate σ K)) :
      ((s.map (scaleGate c)).map (value x l)).sum = c * (s.map (value x l)).sum := by
    rw [List.map_map, ← List.sum_map_mul_left]
    simp only [Function.comp_def, value, scaleGate, mul_assoc]
  unfold observe
  rw [Finset.sum_range_succ', add_comm]
  simp only [join, List.map_append, List.sum_append, scale, Finset.sum_add_distrib,
    Finset.mul_sum]

/-- One formula decomposition, chosen before either the list of probes or
their coordinates. For an actual coefficient use distinct coordinates. -/
theorem first_split {h : ℕ} {p : MvPolynomial σ K} (t : Depth p h) :
    ∃ f : Levels σ K, Valid f h ∧
      ∀ (J : Type) (x : J → σ) (l : List J), 2 ≤ l.length →
        read x l p = observe x l f h := by
  induction t with
  | leaf a =>
    refine ⟨fun _ => [], ⟨fun _ => Nat.zero_le _, by simp⟩, ?_⟩
    intro J x l hl
    rw [read_atom x l _ a hl]
    simp [observe]
  | add _ _ il ir =>
    obtain ⟨f, hf, ef⟩ := il
    obtain ⟨g, hg, eg⟩ := ir
    refine ⟨_, hf.joined hg [] 1 1 (by simp) (by simp), ?_⟩
    intro J x l hl
    rw [read_add, ef J x l hl, eg J x l hl, observe_join]
    simp
  | sub _ _ il ir =>
    obtain ⟨f, hf, ef⟩ := il
    obtain ⟨g, hg, eg⟩ := ir
    refine ⟨_, hf.joined hg [] 1 (-1) (by simp) (by simp), ?_⟩
    intro J x l hl
    rw [read_sub, ef J x l hl, eg J x l hl, observe_join]
    simp [sub_eq_add_neg]
  | @mul p q h tl tr il ir =>
    obtain ⟨f, hf, ef⟩ := il
    obtain ⟨g, hg, eg⟩ := ir
    refine ⟨_, hf.joined hg [⟨1,p,q⟩] (constantCoeff q) (constantCoeff p) (by simp) ?_, ?_⟩
    · simp [tl, tr]
    · intro J x l hl
      have ne : l ≠ [] := by intro e; simp [e] at hl
      rw [read_mul x l p q ne, ef J x l hl, eg J x l hl, observe_join]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, value, one_mul]
      ac_rfl

end DeltaCircuit.AlgebraicComplexity.Valiant.Mixed
