import DeltaCircuitAlgebraicComplexity.ValiantSweepWindowDisagreement
import DeltaCircuitAlgebraicComplexity.ValiantSweepRoutedErrors

/-! A centre may be prescribed independently of all native cuts.
Even the pair of windows witnessing the obstruction is fixed before
either approximation is chosen. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J I W K : Type} [Field K] [Fintype W] [Fintype J] [Fintype I]
  {d p L n r q w b : ℕ} {f : J → Ports W d → K} {l : J → J} {a y : W}

theorem centre_limit (wide : 4 ≤ w) (cnt : q ≤ w^p) :
    2*(q+1) ≤ w^(3*p+1) := by
  have pos : 0 < w := by omega
  have hp : 0 < w^p := pow_pos pos _
  calc
    _ ≤ w^p*4 := by omega
    _ ≤ w^(3*p)*w := Nat.mul_le_mul (Nat.pow_le_pow_right pos (by omega)) wide
    _ = _ := (pow_succ _ _).symm

def CentreTest (F : I → Ports W d → K) (A : I → Finset (Fin d)) (c : Side)
    (b p r : ℕ) : Prop :=
  (∀ i, ∃ h, FitsWindow (A i) c b p r (F i) h) ∧
  ∀ (e : Side) (S : Finset (Fin d)), S ⊆ across d e → 4*p+2+r ≤ S.card →
    ∃ i, Incompatible (A i) S c e b p r (Fintype.card I) (F i)

def CentreLaw (g : J → Ports W d → K) (m p : ℕ) : Prop :=
  let w := Fintype.card W
  ∀ (dir : J → Side), (∀ j, Route d m (dir j)) →
    (∀ j, ¬ Unfillable (g j) (dir j) (w^p)) →
    ∀ (I : Type) [Fintype I] [DecidableEq I] (tag : J → I), Fintype.card I ≤ w^p →
    ∀ (c : Side) (A : I → Finset (Fin d)) (r : ℕ), (∀ j, Aligned (A (tag j)) c (dir j)) →
    (∀ i, A i ⊆ across d c) → (∀ i, 4*(3*p+1)+2+r ≤ (A i).card) →
    CentreTest (batchTable g tag) A c (w^(2*p)) (3*p+1) r

theorem centre_law
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (hd : mergeWidth p L ≤ d)
    (pos : 1 ≤ L) (wide : 32+8*2^d ≤ Fintype.card W)
    (few : Fintype.card J ≤ Fintype.card W^p) (cap : Fintype.card J*n ≤ Fintype.card W^p) :
    CentreLaw (original f l) (mergeWidth p L) p := by
  intro dir large paid I _ _ tag count c A r align cross sz
  obtain ⟨H,quiet,rich,same,native⟩ :=
    batch_witness eq ok hd pos wide few cap dir large paid tag c A align
  refine ⟨fun i => ⟨H i,fits_self (native i) (same i)⟩,?_⟩
  intro e S sub size
  have zero (z) (hz : Off z) : ∑ i, batchTable (original f l) tag i z = 0 := by
    rw [← sum_congr rfl (fun i _ => same i z hz),quiet z hz]
  have lim := batch_scale (by omega : 3 ≤ Fintype.card W) count
  exact fixed_disagreement zero rich same native cross sz sub size (by omega) (by omega)
    (centre_limit (by omega) count) wide

theorem centre_opponent {F : I → Ports W d → K} {A : I → Finset (Fin d)} {c : Side}
    (law : CentreTest F A c b p r) (s : I)
    (sub : A s ⊆ across d c) (sz : 4*p+2+r ≤ (A s).card) :
    ∃ i, i ≠ s ∧ Incompatible (A i) (A s) c c b p r (Fintype.card I) (F i) := by
  obtain ⟨i,hard⟩ := law.2 c (A s) sub sz
  refine ⟨i,?_,hard⟩
  intro eq
  subst i
  obtain ⟨_,fit⟩ := law.1 s
  exact hard.different fit

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
