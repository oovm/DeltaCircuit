import DeltaCircuitInteractive.PCPAlphabetReduction

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet

open BLR Finset

/-- Ordered queries keep multiplicity when two positions read one address. -/
structure View (A : Type) (k : ℕ) where
  addr : Fin k → A
  check : Cube k → Bool

namespace View

variable {A R : Type} {k : ℕ} [NeZero k] (F : R → View A k)

def code (k : ℕ) : Cube k ≃ Fin (2^k) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

def accepts (w : A → Bool) (r : R) := (F r).check (fun i => w ((F r).addr i))

/-- Address vertices store one bit; test vertices commit to an entire
accepting answer string. Each incidence checks one of its positions. -/
def incidence : Instance (A ⊕ R) (R × Fin k) (2^k) := fun p =>
  ⟨.inl ((F p.1).addr p.2), .inr p.1, fun a b =>
    (F p.1).check ((code k).symm b) && (((code k).symm a) 0 == ((code k).symm b) p.2)⟩

theorem satisfied (w : A → Bool) (ok : ∀ r, accepts F w r = true) : Sat (incidence F) := by
  let label : (A ⊕ R) → Fin (2^k) :=
    Sum.elim (fun a => code k (fun _ => w a)) (fun r => code k (fun i => w ((F r).addr i)))
  refine ⟨label, ?_⟩
  rintro ⟨r,i⟩
  simp only [Edge.passes, incidence, label, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply]
  have pass := ok r
  unfold accepts at pass
  simp [pass]

def word (label : (A ⊕ R) → Fin (2^k)) (a : A) : Bool := (code k).symm (label (.inl a)) 0

private theorem row (label : (A ⊕ R) → Fin (2^k)) (r : R)
    (good : ∀ i, (incidence F (r,i)).passes label = true) :
    accepts F (word label) r = true := by
  simp only [Edge.passes, incidence, Bool.and_eq_true, beq_iff_eq] at good
  have eq : (fun i => word label ((F r).addr i)) = (code k).symm (label (.inr r)) :=
    funext fun i => (good i).2
  rw [accepts, eq]
  exact (good 0).1

variable [Fintype R]

theorem rejected_le (label : (A ⊕ R) → Fin (2^k)) :
    weight (fun r => !accepts F (word label) r) ≤ violated (incidence F) label := by
  rw [violated, weight_pair, weight]
  refine sum_le_sum fun r _ => ?_
  by_cases ok : accepts F (word label) r = true
  · simp [ok, bit]
  have fail := mt (row F label r) ok
  obtain ⟨i, hi⟩ := not_forall.mp fail
  unfold weight
  refine le_trans ?_ (single_le_sum (f := fun j => bit (!(incidence F (r,j)).passes label))
    (fun _ _ => Nat.zero_le _) (mem_univ i))
  simp [bit, ok, hi]

theorem gap {a b : ℕ} (far : ∀ w, a * Fintype.card R ≤ b * weight (fun r => !accepts F w r)) :
    Far (incidence F) a (b*k) := by
  intro label
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right k ((far (word label)).trans
    (Nat.mul_le_mul_left b (rejected_le F label)))).trans_eq ?_
  exact Nat.mul_right_comm _ _ _

end View

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet
