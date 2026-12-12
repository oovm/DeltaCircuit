import DeltaCircuitInteractive.PCPScheduleGraph

namespace DeltaCircuit.Interactive.PCP

variable {A X R : Type} {q : ℕ}

theorem Schedule.logs_nodup (p : Schedule A) : p.logs.Nodup := by
  induction p with
  | start => simp [logs]
  | ask p next ih =>
    have inj (b : Bool) : Function.Injective (branch next b) :=
      fun _ _ h => (List.cons.inj h).2
    apply List.nodup_append.mpr
    refine ⟨ih.map (inj false), ih.map (inj true), ?_⟩
    intro a ha b hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    exact fun eq => Bool.false_ne_true (congrArg Prod.snd (List.cons.inj eq).1)

namespace Strategy

variable [DecidableEq A] (P : Strategy X A R q) (x : X)

def label (r : R) (t : {t // t ∈ P.accepting x r}) : P.Node x :=
  ⟨r, t.val, List.mem_toFinset.mpr t.property⟩

def block (r : R) : List (P.Node x) :=
  (P.accepting x r).attach.map (P.label x r)

theorem block_iff (r : R) (v : P.Node x) : v ∈ P.block x r ↔ v.1 = r := by
  constructor
  · intro h
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    rfl
  · rcases v with ⟨s, t⟩
    intro h
    change s = r at h
    subst s
    exact List.mem_map.mpr ⟨⟨t.val, List.mem_toFinset.mp t.property⟩, List.mem_attach _ _, rfl⟩

theorem block_nodup (r : R) : (P.block x r).Nodup := by
  have inj : Function.Injective (P.label x r) :=
    fun _ _ eq => Subtype.ext (congrArg (fun v : P.Node x => v.2.val) eq)
  have nd : (P.accepting x r).Nodup := (P.plan x r).logs_nodup.filter _
  exact nd.attach.map inj

def nodes (rs : List R) : List (P.Node x) := rs.flatMap (P.block x)

theorem nodes_iff (rs : List R) (v : P.Node x) : v ∈ P.nodes x rs ↔ v.1 ∈ rs := by
  simp only [nodes, List.mem_flatMap, block_iff]
  exact ⟨fun ⟨_, hr, eq⟩ => eq.symm ▸ hr, fun hv => ⟨_, hv, rfl⟩⟩

theorem nodes_nodup {rs : List R} (nd : rs.Nodup) : (P.nodes x rs).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun r _ => P.block_nodup x r, nd.imp ?_⟩
  intro r s ne
  apply List.disjoint_left.mpr
  intro v hr hs
  exact ne (((P.block_iff x r v).mp hr).symm.trans ((P.block_iff x s v).mp hs))

theorem nodes_length (rs : List R) : (P.nodes x rs).length ≤ rs.length * 2^q := by
  induction rs with
  | nil => simp [nodes]
  | cons r rs ih =>
    have h : (P.block x r).length ≤ 2^q := by
      simpa only [block, List.length_map, List.length_attach] using P.accepting_length x r
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    change (P.block x r ++ P.nodes x rs).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add h ih

end Strategy

end DeltaCircuit.Interactive.PCP
