import DeltaCircuitAlgebraicComplexity.ValiantGridSeed

/-! One common cost may underprice terminal wires and overprice both
kinds of supplies. Shared labels incur an error per bit, not per assignment. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions

variable {d w n : ℕ} {K : Type} [Field K] {P : Cost (Arena d) K} {δ : ℝ}

structure ApproxTests (P : Cost (Arena d) K) (δ : ℝ) : Prop where
  edge : ∀ e : Fin d, 2 - δ ≤ bit P 0 (fun i => i = .inr (e,false) ∨ i = .inr (e,true))
  diagonal : ∀ (g : Grid d) (s : Profile ℕ), (∀ i ∈ s.slots, i ≤ d) →
    bit P g (members d s) ≤ stepSize d * width d (read g) s + δ
  link : ∀ (g : Grid d) (p : Port d),
    bit P g (fun i => i = .inl (endpoint p) ∨ i = .inr p) ≤ lengthAt d (read g) (stepSize d) p + δ

theorem ApproxTests.target (t : ApproxTests P δ) (w : ℕ) :
    2*(d:ℝ)*w - w*d*δ ≤ (atGrid P 0).val (pad 0 (equality d (Fin (2^w)) K)) := by
  rw [Cost.target_cost]
  have le (e : Fin d) : (w:ℝ)*(2-δ) ≤
      (atGrid P 0).val (array K (along d (0 : Fin (2^w)) e)) := by
    have bit_le := (t.edge e).trans_eq (shared P 0 false _).symm
    exact (mul_le_mul_of_nonneg_left bit_le (Nat.cast_nonneg w)).trans_eq
      ((atGrid P 0).wire_bits _ _ _).symm
  refine le_trans ?_ (Finset.sum_le_sum fun e _ => le e)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem ApproxTests.addresses_le (t : ApproxTests P δ) (nonneg : 0 ≤ δ)
    (g : Grid d) (s : Profile ℕ) (fits : ∀ i ∈ s.slots, i ≤ d) :
    (atGrid P g).val (array K (addresses d s)) ≤
      stepSize d * broadcast d (read g) s + s.total * δ := by
  induction s with
  | tip i =>
    rw [addresses_tip,broadcast,Profile.total,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    exact (atGrid P g).unit.le
  | node j l r il ir =>
    have left := il (fun i hi => fits i (by simp [Profile.slots,hi]))
    have right := ir (fun i hi => fits i (by simp [Profile.slots,hi]))
    have diag := (shared P g false _).le.trans (t.diagonal g (.node j l r) fits)
    have pack := (atGrid P g).share_bits (member_exists (.node j l r) fits) j 0
    have top := pack.le.trans (mul_le_mul_of_nonneg_left diag (Nat.cast_nonneg j))
    have one : 1 ≤ l.leaves + r.leaves := by
      obtain ⟨i,hi⟩ := slot_nonempty l
      rw [← Profile.length_slots]
      exact Nat.succ_le_of_lt ((List.length_pos_of_mem (List.mem_dedup.mp hi)).trans_le
        (Nat.le_add_right _ _))
    have scale := mul_le_mul_of_nonneg_right
      (show (j:ℝ) ≤ (j:ℝ)*(l.leaves+r.leaves) by
        exact_mod_cast (Nat.le_mul_of_pos_right j one)) nonneg
    rw [addresses_node,broadcast,Profile.total]
    push_cast
    refine ((atGrid P g).pair_le _ _).trans
      ((add_le_add top (((atGrid P g).pair_le _ _).trans (add_le_add left right))).trans ?_)
    linarith only [scale]

theorem ApproxTests.routes (t : ApproxTests P δ) (g : Grid d) (a : Fin (2^w)) :
    (∑ p : Port d, (atGrid P g).val (array K (wire a (.inl (endpoint p)) (.inr p)))) ≤
      w * routeLength d (read g) (stepSize d) + 2*d*w*δ := by
  have le (p : Port d) := ((atGrid P g).wire_bits a (.inl (endpoint p)) (.inr p)).le.trans
    (mul_le_mul_of_nonneg_left ((shared P g false _).le.trans (t.link g p)) (Nat.cast_nonneg w))
  refine (Finset.sum_le_sum fun p _ => le p).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,length_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul]
  simp only [Port,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem broadcast_encode (s : Profile ℕ) (size : 4^n ≤ d+1) (t : Profile ℕ)
    (fits : ∀ i ∈ t.slots, i ≤ d) :
    broadcast d (read (encode s size)) t = broadcast d (site s n) t := by
  induction t with
  | tip => rfl
  | node j l r il ir =>
    rw [broadcast,broadcast,width_encode s size _ fits,
      il (fun i hi => fits i (by simp [Profile.slots,hi])),
      ir (fun i hi => fits i (by simp [Profile.slots,hi]))]

theorem ApproxTests.tree (t : ApproxTests P δ) (nonneg : 0 ≤ δ)
    (size : 4^n ≤ d+1) (g : Group ℕ (Fin (2^w)) K)
    (ord : g.tree.slots.Perm (List.range (d+1))) :
    (atGrid P 0).val (pad 0 (expose d 0 0 g)) ≤
      supply d w (stepSize d) (site g.tree n) g.tree + (g.tree.total + 2*(d:ℝ)*w)*δ := by
  let z := encode g.tree size
  have fits : ∀ i ∈ g.tree.slots, i ≤ d :=
    fun _ hi => Nat.le_of_lt_succ (List.mem_range.mp (ord.mem_iff.mp hi))
  have link := t.routes z (0 : Fin (2^w))
  have lengths : routeLength d (read z) (stepSize d) = routeLength d (site g.tree n) (stepSize d) := by
    rw [← length_sum,← length_sum]
    exact Finset.sum_congr rfl fun p _ => length_encode g.tree size _ p
  rw [lengths] at link
  have addr := t.addresses_le nonneg z g.tree fits
  rw [broadcast_encode g.tree size _ fits] at addr
  have total := cost_le_supply g.tree d n w (ord.nodup_iff.mpr List.nodup_range)
    (u := stepSize d) (by unfold stepSize; positivity)
  rw [common, ← common P z]
  apply ((atGrid P z).mono (expose_restriction 0 0 g ord)).trans
  unfold input
  refine ((atGrid P z).pair_le _ _).trans
    ((add_le_add addr (((atGrid P z).bundle_le _).trans link)).trans ?_)
  linarith only [total]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
