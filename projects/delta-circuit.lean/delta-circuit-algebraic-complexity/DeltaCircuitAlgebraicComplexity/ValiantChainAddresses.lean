import DeltaCircuitAlgebraicComplexity.ValiantChainIdentity
import DeltaCircuitAlgebraicComplexity.ValiantPathPositives

/-!
Alternating row and column words give distinct coefficient addresses in
the finite complete family. Every additive weight is separable on them.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain
open MvPolynomial

abbrev Index (n : ℕ) := Word (Fin (n+1)) (n+1)

variable {n : ℕ}

namespace Address

def number : Option (Fin (n+1)) → ℕ
  | none => n+1
  | some i => i.val

theorem numbering (n : ℕ) : (slots n).map number = List.range (n+2) := by
  rw [slots, List.map_append, List.map_ofFn, List.range_succ]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_ofFn, List.getElem_range]
    rfl

private theorem map_wires {I J Q : Type} (f : I → J) (e : J → Q × Q) (l : List I)
    (a b : Q) : wires (e ∘ f) l a b ↔ wires e (l.map f) a b := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, wires, wires, ih]; rfl

def edges (x y : Index n) := alternate 0 (n+1) 0 x y ∘ (number (n := n))

theorem match_iff (x y : Index n) : wires (edges x y) (slots n) 0 0 ↔ x = y := by
  rw [edges, map_wires, numbering, word_match, and_iff_right rfl]

theorem side (i : Option (Fin (n+1))) :
    (∀ x y z : Index n, edges x y i = edges x z i) ∨
    (∀ x y z : Index n, edges x y i = edges z y i) := by
  rcases one_side (0 : Fin (n+1)) (n+1) (number i) with l | r
  · exact .inl (l 0)
  · exact .inr (r 0 0)

theorem live (x y : Index n) (i) : edges x y i ∈ liveSet n i := by
  rcases side i with l | r
  · rw [l x y x]
    exact live_of_wires _ ((match_iff x x).mpr rfl) i
  · rw [r x y y]
    exact live_of_wires _ ((match_iff y y).mpr rfl) i

def addr (x y : Index n) : Vars n →₀ ℕ :=
  Mixed.powers ((slots n).map (pick (edges x y)))

theorem degree (x y : Index n) : (addr x y).degree = n+2 := by
  simp [addr, Mixed.powers_degree, slots]

open scoped Classical in
theorem read (K : Type) [Field K] (x y : Index n) :
    (squareEntry K n).coeff (addr x y) = if x = y then 1 else 0 := by
  rw [squareEntry, addr, coefficient K _ (slots_nodup n)]
  simp [match_iff]

theorem rectangle_read (K : Type) [Field K] (x y : Index n) :
    (rectangle K (liveSet n) (slots n)).coeff (addr x y) = 1 :=
  rectangle_coeff K _ _ (slots_nodup n) _ (fun i _ => live x y i)

theorem switch (x y u v : Index n) :
    addr x y + addr u v = addr x v + addr u y := by
  unfold addr
  generalize slots n = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, Mixed.powers]
    rw [add_add_add_comm, ih, add_add_add_comm _ (Finsupp.single _ _) _ (Finsupp.single _ _)]
    congr 1
    unfold pick
    rcases side i with l | r
    · rw [l x y v, l u v y]
    · rw [r x y u, r u v x, add_comm]

private theorem same_edges {x y u v : Index n} (eq : addr x y = addr u v) :
    edges x y = edges u v := by
  funext i
  have mem : i ∈ slots n := by
    cases i with
    | none => simp [slots]
    | some i => exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have pos : 0 < addr u v (pick (edges x y) i) := by
    rw [← eq]
    exact Mixed.powers_pos _ _ (List.mem_map.mpr ⟨i,mem,rfl⟩)
  have has : pick (edges x y) i ∈ (slots n).map (pick (edges u v)) :=
    by_contra fun no => pos.ne' (Mixed.powers_zero no)
  obtain ⟨j,_,h⟩ := List.mem_map.mp has
  have ji : j = i := congrArg Prod.fst h
  subst j
  exact congrArg Prod.snd h.symm

theorem injective : Function.Injective (fun z : Index n × Index n => addr z.1 z.2) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ eq
  have h := same_edges eq
  have hx : edges x u = edges u u := by
    funext i
    rcases side i with l | r
    · rw [l x u y, l u u v, h]
    · exact r _ _ _
  have hy : edges x y = edges x v := by
    funext i
    rcases side i with l | r
    · exact l _ _ _
    · rw [r x v u, h]
  have xu : x = u := (match_iff x u).mp (hx.symm ▸ (match_iff u u).mpr rfl)
  have eq' : edges y y = edges y v := by
    funext i
    rcases side i with l | r
    · exact l _ _ _
    · rw [r y y x, r y v x, hy]
  have yv : y = v := (match_iff y v).mp (eq' ▸ (match_iff y y).mpr rfl)
  exact Prod.ext xu yv

end Address
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain
