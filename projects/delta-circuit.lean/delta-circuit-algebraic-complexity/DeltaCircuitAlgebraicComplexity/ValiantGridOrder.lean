import DeltaCircuitAlgebraicComplexity.ValiantGridEvaluation

/-! Read the vertices once in any fixed order. The matrix used at a vertex
can be an arbitrary function of its four bits. Only correctness of one
entry on complete records is required. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
open Matrix Finset

variable {n : ℕ} {K R : Type} [Field K] [Fintype R] [DecidableEq R]

abbrev Steps (n : ℕ) (R K : Type) := Vertex n → (Port → Bool) → Matrix R R K

def scan (w : Steps n R K) (order : List (Vertex n)) (z : Record n) : Matrix R R K :=
  (order.map (fun v => w v (z v))).prod

theorem scan_congr (w : Steps n R K) (l : List (Vertex n)) (z t : Record n)
    (same : ∀ v ∈ l, z v = t v) : scan w l z = scan w l t := by
  unfold scan
  exact congrArg List.prod (List.map_congr_left (fun v hv => congrArg (w v) (same v hv)))

theorem scan_cut (w : Steps n R K) (l r : List (Vertex n)) (a b : R)
    (nd : (l ++ r).Nodup) (ok : ∀ z, scan w (l ++ r) z a b = test K z) :
    2 ^ Fintype.card (Boundary (inside l.toFinset)) ≤ Fintype.card R := by
  refine cut_factor l.toFinset (fun z j => scan w l z a j) (fun z j => scan w r z j b) ?_ ?_ ?_
  · intro z t h
    rw [scan_congr w l z t (fun v hv => h v (List.mem_toFinset.mpr hv))]
  · intro z t h
    have disj := (List.nodup_append.mp nd).2.2
    rw [scan_congr w r z t (fun v hv => h v (fun hm => disj v (List.mem_toFinset.mp hm) v hv rfl))]
  · intro z
    rw [← ok]
    simp only [scan,List.map_append,List.prod_append,Matrix.mul_apply]

theorem scan_width (hn : 2 ≤ n) (w : Steps n R K) (order : List (Vertex n)) (a b : R)
    (nd : order.Nodup) (len : order.length = (n+1)^2)
    (ok : ∀ z, scan w order z a b = test K z) :
    2 ^ (n+2) ≤ Fintype.card R := by
  let t := checkpoint (n+1)
  have split := List.take_append_drop t order
  have nd' : (order.take t ++ order.drop t).Nodup := by rwa [split]
  have size : (order.take t).toFinset.card = t := by
    rw [List.toFinset_card_of_nodup (List.nodup_append.mp nd').1,List.length_take,len,min_eq_left]
    have := (checkpoint_bounds (n+1) (by omega)).2.2
    unfold t
    omega
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (checkpoint_boundary hn _ size)).trans
    (scan_cut w _ _ a b nd' (by rwa [split]))

end DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
