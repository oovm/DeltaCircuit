import DeltaCircuit.TransparentResponse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite

namespace DeltaCircuit.Circuit

variable {V D : Type*} {spec : GateSpecification V D} (c : Circuit V D spec)

/-- The value ports visible to the difference computation. Transparent gates have none. -/
abbrev MixNode := {i : Fin c.nodes.length // ¬ (c.nodes.get i).IsTransparent}
abbrev MixPort := Σ i : c.MixNode, Fin (c.nodes.get i.val).gate.arity

private theorem existsBase (x : Fin c.inputs → V) :
    ∃ a : Nat → V, (∀ i : Fin c.inputs, a i = x i) ∧ c.Consistent a := by
  obtain ⟨y, dy, run⟩ := c.exists_dualCompiled x (fun _ => spec.zeroDelta)
  obtain ⟨a, ha, _, hc⟩ := valueProjectionSound c _ _ _ _ run
  exact ⟨a, ha, hc⟩

/-- All entries come from a single unperturbed execution, independent of the later probe. -/
noncomputable def mixRecord (x : Fin c.inputs → V) (p : c.MixPort) : V :=
  let node := c.nodes.get p.1.val
  (c.existsBase x).choose (node.sources.get (Fin.cast node.sources_length.symm p.2))

private theorem record_at {x : Fin c.inputs → V} {a : Nat → DualRail V D}
    {d : Fin c.inputs → D} (input : ∀ i : Fin c.inputs, a i = ⟨x i, d i⟩)
    (run : c.DualConsistent a) (p : c.MixPort) :
    c.mixRecord x p =
      (a ((c.nodes.get p.1.val).sources.get
        (Fin.cast (c.nodes.get p.1.val).sources_length.symm p.2))).value := by
  obtain ⟨baseInput, baseRun⟩ := (c.existsBase x).choose_spec
  apply CoveredBy.agree (boundary := {w | w < c.inputs}) baseRun (b := fun w => (a w).value)
  · exact fun i => congrArg DualRail.value (run i)
  · intro w hw
    let i : Fin c.inputs := ⟨w, hw⟩
    exact (baseInput i).trans (congrArg DualRail.value (input i)).symm
  · apply c.coveredBy_inputs
    exact (c.wellFormed p.1.val _ (List.get_mem ..)).trans (Nat.add_lt_add_left p.1.val.isLt _)

private theorem gateResponseEq (g : Gate V D spec) (x y : Fin g.arity → V)
    (d : Fin g.arity → D) (same : ¬ g.IsTransparent → x = y) :
    g.deltaEvaluate x d = g.deltaEvaluate y d := by
  cases g with
  | transparent => rfl
  | mixing => rw [same (by simp [Gate.IsTransparent])]

/-- At fixed input change, equal records force equal output changes throughout the DAG. -/
theorem mixRecord_response_eq {x x' d y y' dy dy'}
    (same : c.mixRecord x = c.mixRecord x') (l : DualCompiled c x d y dy)
    (r : DualCompiled c x' d y' dy') : dy = dy' := by
  obtain ⟨a, ia, oa, ca⟩ := l
  obtain ⟨b, ib, ob, cb⟩ := r
  have agree (w : Nat) (covered : c.CoveredBy {j | j < c.inputs} w) : (a w).delta = (b w).delta := by
    induction covered with
    | boundary h =>
      let i : Fin c.inputs := ⟨_, h⟩
      exact (congrArg DualRail.delta (ia i)).trans (congrArg DualRail.delta (ib i)).symm
    | gate i _ ih =>
      rw [ca i, cb i]
      let node := c.nodes.get i
      let src := fun (k : Fin node.gate.arity) => node.sources.get (Fin.cast node.sources_length.symm k)
      change node.gate.deltaEvaluate (fun k => (a (src k)).value) (fun k => (a (src k)).delta) =
        node.gate.deltaEvaluate (fun k => (b (src k)).value) (fun k => (b (src k)).delta)
      have hd : (fun k => (a (src k)).delta) = (fun k => (b (src k)).delta) :=
        funext fun _ => ih _ (List.get_mem ..)
      rw [hd]
      apply gateResponseEq
      intro mix
      funext k
      let p : c.MixPort := ⟨⟨i, mix⟩, k⟩
      exact (c.record_at ia ca p).symm.trans ((congrFun same p).trans (c.record_at ib cb p))
  funext k
  have h := agree _ (c.coveredBy_inputs _ (c.outputs_valid _ (List.get_mem c.outputs k)))
  exact (congrArg DualRail.delta (oa k)).symm.trans (h.trans (congrArg DualRail.delta (ob k)))

/-- Any task observable from the output change factors through the record of value ports. -/
theorem response_factors {O : Type*} [Nonempty O] (task : (Fin c.inputs → V) → (Fin c.inputs → D) → O)
    (read : (Fin c.outputs.length → D) → O)
    (correct : ∀ x d y dy, DualCompiled c x d y dy → task x d = read dy) :
    FactorsThrough task c.mixRecord := by
  apply factorsThrough_of_fibers
  intro x x' eqRecord
  funext d
  obtain ⟨y, dy, l⟩ := c.exists_dualCompiled x d
  obtain ⟨y', dy', r⟩ := c.exists_dualCompiled x' d
  exact (correct _ _ _ _ l).trans ((congrArg read (c.mixRecord_response_eq eqRecord l r)).trans
    (correct _ _ _ _ r).symm)

/-- Finite alphabet bound on the number of distinct response rows. -/
theorem response_card_le [Finite V] {O : Type*} [Nonempty O]
    (task : (Fin c.inputs → V) → (Fin c.inputs → D) → O) (read : (Fin c.outputs.length → D) → O)
    (correct : ∀ x d y dy, DualCompiled c x d y dy → task x d = read dy) :
    Nat.card (Residuals task) ≤ Nat.card V ^ Nat.card c.MixPort := by
  classical
  let e := (c.response_factors task read correct).residualEmbedding
  simpa only [Nat.card_fun] using Nat.card_le_card_of_injective e e.injective

/-- Repeated wires may be counted several times; arbitrary sharing needs no independence assumption. -/
theorem mixPort_card_le (r : Nat) (bounded : ∀ i : c.MixNode, (c.nodes.get i.val).gate.arity ≤ r) :
    Nat.card c.MixPort ≤ Nat.card c.MixNode * r := by
  classical
  let pack (p : c.MixPort) : c.MixNode × Fin r := (p.1, Fin.castLE (bounded p.1) p.2)
  have hinj : Function.Injective pack := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    obtain rfl : i = j := congrArg Prod.fst h
    have hk : k.val = l.val := congrArg (fun a : c.MixNode × Fin r => a.2.val) h
    rw [Fin.ext hk]
  simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective pack hinj

end DeltaCircuit.Circuit
