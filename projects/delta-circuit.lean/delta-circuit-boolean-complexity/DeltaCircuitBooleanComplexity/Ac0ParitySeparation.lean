import DeltaCircuitBooleanComplexity.Ac0Asymptotic

namespace DeltaCircuit.BooleanComplexity

theorem parity_zero (n : Nat) : parity n (fun _ => false) = false := by
  induction n <;> simp_all [parity]

theorem parity_add (n : Nat) (u v : Fin n → Bool) :
    parity n (fun i => u i != v i) = (parity n u != parity n v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have interchange (a b c d : Bool) : ((a != b) != (c != d)) = ((a != c) != (b != d)) := by
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    rw [parity, parity, parity, ih (fun i => u i.succ) (fun i => v i.succ)]
    exact interchange _ _ _ _

/-- Unbounded parity is a transparent gate for the actual XOR perturbation. -/
def parityGate (n : Nat) : Gate Bool Bool booleanSpecification :=
  .transparent n {
    evaluate := parity n
    deltaEvaluate := parity n
    deltaEvaluate_zero := parity_zero n
    deltaEvaluate_add := parity_add n }

theorem parityGate_exact (n : Nat) :
    (parityGate n).IsExact booleanSpecification.perturbValue := by
  intro u v
  exact (parity_add n u v).symm

def WithParity (c : BoolCircuit) : Prop :=
  ∀ i : Fin c.nodes.length, DeMorganNode (c.nodes.get i) ∨
    ∃ m, (c.nodes.get i).gate = parityGate m

def InAC0Mod2 := InConstantDepth WithParity

theorem ac0_subset_ac0_mod2 {f : ∀ n, BooleanFn n} (h : InAC0 f) : InAC0Mod2 f := by
  obtain ⟨r, a, k, N, family⟩ := h
  refine ⟨r, a, k, N, fun n hn => ?_⟩
  obtain ⟨c, inputs, gates, depth, size, out⟩ := family n hn
  exact ⟨c, inputs, fun i => Or.inl (gates i), depth, size, out⟩

def parityNode (n : Nat) : Node Bool Bool booleanSpecification :=
  ⟨parityGate n, List.ofFn (fun i : Fin n => i.val), List.length_ofFn⟩

def parityCircuit (n : Nat) : BoolCircuit where
  inputs := n
  nodes := [parityNode n]
  outputs := [n]
  wellFormed := by
    intro i j hj
    have lt : i.val < 1 := i.isLt
    have hi : i = 0 := Fin.ext (show i.val = 0 by omega)
    subst i
    change j ∈ List.ofFn (fun i : Fin n => i.val) at hj
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hj
    exact p.isLt
  outputs_valid := by simp

theorem parityCircuit_depth (n : Nat) : (parityCircuit n).depth = 1 := by
  have flat (xs : List Nat) :
      xs.foldl (fun acc j => max acc (if j < n then 0 else
        (([] : List Nat)[j - n]?).getD 0)) 0 = 0 := by
    induction xs <;> simp_all
  unfold Circuit.depth Circuit.layers
  change List.foldl max 0 ([] ++ [List.foldl (fun acc j => max acc (if j < n then 0 else
    (([] : List Nat)[j - n]?).getD 0)) 0 (parityNode n).sources + 1]) = 1
  rw [flat]
  rfl

theorem parityCircuit_computes (n : Nat) :
    ComputesAt (parityCircuit n) ⟨0, by simp [parityCircuit]⟩ (parity n) := by
  intro x y run
  obtain ⟨a, hin, hout, hc⟩ := run
  rw [← hout]
  have first := hc ⟨0, by simp [parityCircuit]⟩
  change a n = (parityNode n).evaluate a at first
  change a n = parity n x
  rw [first]
  unfold Node.evaluate
  change parity n (fun k : Fin n => a ((parityNode n).sources.get _)) = _
  apply congrArg (parity n)
  funext i
  simp only [parityNode, List.get_eq_getElem, List.getElem_ofFn]
  exact hin i

theorem parity_in_ac0_mod2 : InAC0Mod2 parity := by
  refine ⟨1, 1, 0, 0, fun n _ =>
    ⟨parityCircuit n, rfl, ?_, (parityCircuit_depth n).le, ?_, ⟨_, parityCircuit_computes n⟩⟩⟩
  · intro i
    have lt : i.val < 1 := i.isLt
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (show i.val = 0 by omega)
    subst i
    exact Or.inr ⟨n, rfl⟩
  · simp [Circuit.size, parityCircuit]

theorem ac0_strict_subset_ac0_mod2 :
    { f | InAC0 f } ⊂ { f | InAC0Mod2 f } := by
  refine ⟨fun _ h => ac0_subset_ac0_mod2 h, fun back => ?_⟩
  exact parity_not_in_ac0 (back (a := parity) parity_in_ac0_mod2)

end DeltaCircuit.BooleanComplexity
