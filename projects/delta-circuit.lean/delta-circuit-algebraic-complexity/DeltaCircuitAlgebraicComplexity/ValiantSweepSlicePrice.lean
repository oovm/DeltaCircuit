import DeltaCircuitAlgebraicComplexity.ValiantSweepPortProjection

/-! A wrong address costs one product to repair, before interpolation.
Only the total dimension of the two declared slice spaces at each joint
is paid for, independent of the number of terms assigned to a space. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W X K I : Type} [Field K] {d b m : ℕ} {c : Side}
  {F G : Ports W d → K} {P : Pin d → Interpolator W K}
  {U : Pin d → Submodule K (W → K)} {e : Fin d → X ↪ W}

theorem patch_points (c : Side) (E : Finset (Ports W d)) (f : Ports W d → K) :
    ∃ h, Readable c E.card h ∧ ∀ z, h z = if z ∈ E then f z else 0 := by
  let term := fun y z => if z = y then f y else (0 : K)
  have low (y : Ports W d) : Readable c 1 (term y) := by
    let l := fun x => if join c x y = y then f y else 0
    let r := fun z => if join c y z = y then (1 : K) else 0
    refine ⟨1,le_rfl,?_⟩
    have eq : cutTable c (term y) = fun x z => l x * r z := by
      funext x z
      rw [cutTable]
      unfold term l r
      simp only [join_eq c x z y]
      split_ifs <;> simp <;> tauto
    rw [eq]
    exact Separated.single l r
  refine ⟨subtotal term E,by simpa using read_batch E (fun j _ => low j),?_⟩
  intro z
  simp [subtotal,term]

def liftPorts (e : Fin d → X ↪ W) (z : Ports X d) : Ports W d :=
  (fun i => e i (z.1 i),fun i => e i (z.2 i))

theorem restrict_read (e : Fin d → X ↪ W) (low : Readable c b F) :
    Readable c b (F ∘ liftPorts e) := by
  obtain ⟨t,le,rep⟩ := low
  refine ⟨t,le,?_⟩
  convert pull_table rep (liftPorts e) (liftPorts e) using 1
  funext x y
  apply congrArg F
  apply Prod.ext <;> funext i <;> simp only [liftPorts,join] <;> split <;> rfl

variable [Fintype W]

def selected (P : Pin d → Interpolator W K) (e : Fin d → X ↪ W) (F : Ports W d → K) :=
  sweepPins P (allPins d) F ∘ liftPorts e

theorem selected_read (P : Pin d → Interpolator W K) (e : Fin d → X ↪ W)
    (low : Readable c b F) : Readable c b (selected P e F) :=
  restrict_read e (sweepPins_read P _ low)

theorem selected_sum (P : Pin d → Interpolator W K) (e : Fin d → X ↪ W)
    (f : I → Ports W d → K) (S : Finset I) :
    selected P e (subtotal f S) = subtotal (fun j => selected P e (f j)) S :=
  funext fun z => sweepPins_sum P (allPins d) f S (liftPorts e z)

theorem selected_plus (P : Pin d → Interpolator W K) (e : Fin d → X ↪ W)
    (F G : Ports W d → K) : selected P e (F+G) = selected P e F + selected P e G := by
  let f := fun i : Bool => if i then F else G
  have h := selected_sum P e f univ
  have eq : subtotal f univ = F+G := by funext z; simp [subtotal,f]
  rw [eq] at h
  rw [h]
  funext z
  simp [subtotal,f]

theorem selected_kill (good : Restores P U) (clear : ∀ z, Clear P (liftPorts e z))
    (slice : InSlice U F) : selected P e F = 0 :=
  funext fun z => sweepPins_vanish good slice _ (clear z)

theorem selected_diag (apart : ApartPins P) (clear : ∀ z, Clear P (liftPorts e z))
    (quiet : ∀ z, Off z → F z = 0) (z : Ports X d) : selected P e F z = F (liftPorts e z) :=
  sweepPins_diag apart quiet _ _ (clear z)

omit [Fintype W] in
theorem lift_off (e : Fin d → X ↪ W) {z : Ports X d} (bad : Off z) : Off (liftPorts e z) :=
  fun eq => bad (funext fun i => (e i).injective (congrFun eq i))

variable [Fintype X]

theorem slice_price (a y : W) (x : X) (root : c 0 = true) (cross : m ≤ (boundary c d).card)
    (size : m ≤ d) (low : Readable c b G)
    (room : ∀ i, Fintype.card X + (Module.finrank K (U (i,false)) +
      Module.finrank K (U (i,true))) ≤ Fintype.card W)
    (f : I → Ports W d → K) (S : Finset I) (free : ∀ i ∈ S, InSlice U (f i))
    (E : Finset (Ports W d))
    (ok : ∀ z ∉ E, target K (List.range (d+1)) a y (input a y z) = G z + subtotal f S z) :
    Fintype.card X^m ≤ b + E.card := by
  let T := fun z : Ports W d => target K (List.range (d+1)) a y (input a y z)
  obtain ⟨h,cheap,val⟩ := patch_points c E (fun z => T z - (G z + subtotal f S z))
  have eq : T = (G+h)+subtotal f S := by
    funext z
    simp only [Pi.add_apply,val]
    split
    · ring
    · next out => rw [add_zero]; exact ok z out
  obtain ⟨P,e,apart,good,clear⟩ := plan_exists U room
  have kill : selected P e (subtotal f S) = 0 := by
    rw [selected_sum]
    exact funext fun z => sum_eq_zero fun j hj => congrFun (selected_kill good clear (free j hj)) z
  have paid : Readable c (b+E.card) (selected P e T) := by
    rw [eq,selected_plus,kill,add_zero]
    exact selected_read P e (read_plus low cheap)
  have quiet (z) (bad : Off z) : T z = 0 := by
    exact (diagonal_input K a y z).trans (ite_eq_right bad)
  have all : live line (selected P e T) = univ := by
    ext z
    simp only [live,mem_filter,mem_univ,true_and]
    rw [selected_diag apart clear quiet]
    simp [T,diagonal_input,liftPorts,line]
  obtain ⟨t,le,rep⟩ := paid
  have bound := one_diagonal (f := selected P e T) x root cross rep
    (fun z hz => (selected_diag apart clear quiet z).trans (quiet _ (lift_off e hz)))
  rw [all,card_univ,Fintype.card_fun,Fintype.card_fin] at bound
  have pos := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x⟩)
  apply le_trans _ le
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos (d-m))
  rwa [← pow_add,Nat.add_sub_of_le size]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
