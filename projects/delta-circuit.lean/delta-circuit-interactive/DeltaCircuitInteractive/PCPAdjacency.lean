import DeltaCircuitInteractive.PCPNodeList

namespace DeltaCircuit.Interactive.PCP.Strategy

variable {A X R : Type} [DecidableEq A] {q n : ℕ} (P : Strategy X A R q) (x : X)

/-- Build the dense matrix once the public list of random tapes is supplied. -/
def matrix (rs : List R) : List (List Bool) :=
  let vs := P.nodes x rs
  vs.map fun u => vs.map fun v => clash u.2.val v.2.val

theorem matrix_shape (rs : List R) :
    (P.matrix x rs).length = (P.nodes x rs).length ∧
      ∀ row ∈ P.matrix x rs, row.length = (P.nodes x rs).length := by
  constructor
  · exact List.length_map _
  · intro row hr
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    exact List.length_map _

theorem matrix_entry (rs : List R) (i j : Fin (P.nodes x rs).length) :
    (((P.matrix x rs)[i.val]?).bind (fun row => row[j.val]?)) = some true ↔
      (P.graph x).Adj ((P.nodes x rs).get i) ((P.nodes x rs).get j) := by
  simp only [matrix, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem j.isLt, Option.map_some, Option.bind_some, Option.some.injEq]
  rfl

/-- The row number determines a unique vertex and every vertex occurs. -/
theorem index_bijective {rs : List R} (nd : rs.Nodup) (full : ∀ r, r ∈ rs) :
    Function.Bijective (P.nodes x rs).get := by
  constructor
  · exact fun _ _ eq => (P.nodes_nodup x nd).get_inj_iff.mp eq
  · exact fun v => List.get_of_mem ((P.nodes_iff x rs v).mpr (full _))

/-- With numbered tapes there is no enumeration premise. -/
theorem numbered_matrix (Q : Strategy X A (Fin n) q) :
    Function.Bijective (Q.nodes x (List.finRange n)).get ∧
      (Q.matrix x (List.finRange n)).length ≤ n * 2^q := by
  refine ⟨Q.index_bijective x (List.nodup_finRange n) List.mem_finRange, ?_⟩
  rw [(Q.matrix_shape x _).1]
  simpa only [List.length_finRange] using Q.nodes_length x (List.finRange n)

end DeltaCircuit.Interactive.PCP.Strategy
