import DeltaCircuit.CircuitDAG

namespace DeltaCircuit.Circuit

variable {V D : Type*} {spec : GateSpecification V D}

private def lookupLevel (n : Nat) (ls : List Nat) (s : Nat) : Nat :=
  if s < n then 0 else (ls[s - n]?).getD 0

private def extendLevels (n : Nat) (ls : List Nat) (node : Node V D spec) : List Nat :=
  ls ++ [node.sources.foldl (fun acc s => max acc (lookupLevel n ls s)) 0 + 1]

private theorem fold_bound (f : Nat → Nat) (xs : List Nat) (a : Nat) :
    a ≤ xs.foldl (fun b i => max b (f i)) a ∧
    ∀ i ∈ xs, f i ≤ xs.foldl (fun b j => max b (f j)) a := by
  induction xs generalizing a with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons]
    obtain ⟨bound, rest⟩ := ih (max a (f j))
    refine ⟨le_trans (Nat.le_max_left ..) bound, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · exact le_trans (Nat.le_max_right ..) bound
    · exact rest i h

/-- Appending a node preserves all entries already used by earlier nodes. -/
private theorem levels_spec (n : Nat) (nodes : List (Node V D spec)) :
    let ls := nodes.foldl (extendLevels n) []
    ls.length = nodes.length ∧
    ∀ i node, nodes[i]? = some node →
      ∃ h, ls[i]? = some h ∧ 0 < h ∧
        ∀ s ∈ node.sources, s < n + i → lookupLevel n ls s < h := by
  induction nodes using List.reverseRecOn with
  | nil => simp
  | append_singleton ns x ih =>
    obtain ⟨len, prev⟩ := ih
    let ls := ns.foldl (extendLevels n) []
    let h := x.sources.foldl (fun a s => max a (lookupLevel n ls s)) 0 + 1
    have length : ls.length = ns.length := len
    rw [List.foldl_append]
    change (ls ++ [h]).length = (ns ++ [x]).length ∧ _
    have stable (s : Nat) (early : s < n + ns.length) :
        lookupLevel n (ls ++ [h]) s = lookupLevel n ls s := by
      unfold lookupLevel
      split
      · rfl
      · rw [List.getElem?_append_left (by omega : s - n < ls.length)]
    refine ⟨by simp [length], ?_⟩
    intro i node atNode
    change ∃ v, (ls ++ [h])[i]? = some v ∧ 0 < v ∧
      ∀ s ∈ node.sources, s < n + i → lookupLevel n (ls ++ [h]) s < v
    by_cases early : i < ns.length
    · rw [List.getElem?_append_left early] at atNode
      obtain ⟨v, hv, pos, prior⟩ := prev i node atNode
      refine ⟨v, ?_, pos, fun s hs lt => ?_⟩
      · rw [List.getElem?_append_left (by omega : i < ls.length)]
        exact hv
      · rw [stable s (by omega)]
        exact prior s hs lt
    · have lim := (List.getElem?_eq_some_iff.mp atNode).choose
      simp only [List.length_append, List.length_singleton] at lim
      have ix : i = ns.length := by omega
      subst i
      rw [List.getElem?_append_right (le_refl _)] at atNode
      simp at atNode
      subst node
      refine ⟨h, ?_, Nat.succ_pos _, fun s hs lt => ?_⟩
      · rw [List.getElem?_append_right (by omega : ls.length ≤ ns.length), length]
        simp
      · rw [stable s lt]
        exact Nat.lt_succ_of_le ((fold_bound (lookupLevel n ls) x.sources 0).2 s hs)

variable (c : Circuit V D spec)

/-- Inputs have level zero. Each valid gate output has its computed layer. -/
def wireDepth (wire : Nat) := lookupLevel c.inputs c.layers wire

theorem wireDepth_input {s : Nat} (h : s < c.inputs) : c.wireDepth s = 0 := by
  simp [wireDepth, lookupLevel, h]

theorem wireDepth_le (s : Nat) : c.wireDepth s ≤ c.depth := by
  unfold wireDepth lookupLevel
  split
  · exact Nat.zero_le _
  · cases hx : c.layers[s - c.inputs]? with
    | none => exact Nat.zero_le _
    | some a =>
      exact (fold_bound id c.layers 0).2 a (List.mem_iff_getElem?.mpr ⟨_, hx⟩)

theorem wireDepth_gate (i : Fin c.nodes.length) :
    0 < c.wireDepth (c.inputs + i.val) ∧
    ∀ s ∈ (c.nodes.get i).sources, c.wireDepth s < c.wireDepth (c.inputs + i.val) := by
  obtain ⟨h, atGate, pos, earlier⟩ := (levels_spec c.inputs c.nodes).2 i.val (c.nodes.get i)
    (List.getElem?_eq_getElem i.isLt)
  change c.layers[i.val]? = some h at atGate
  have eq : c.wireDepth (c.inputs + i.val) = h := by
    simp [wireDepth, lookupLevel, atGate]
  rw [eq]
  exact ⟨pos, fun s hs => earlier s hs (c.wellFormed i s hs)⟩

end DeltaCircuit.Circuit
