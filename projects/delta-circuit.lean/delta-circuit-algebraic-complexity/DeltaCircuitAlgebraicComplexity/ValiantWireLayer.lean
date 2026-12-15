import DeltaCircuitAlgebraicComplexity.ValiantWirePeel

/-! One row and one family of weights for an entire layer. Within the
layer each product may see arbitrary other row coordinates. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Slices
open Finset
open scoped Classical

variable {K Q J I : Type} [Field K] [Fintype Q] [Fintype J] [Fintype I]
  (d : I → J) (u : (i : I) → Rest J Q (d i) → Q → K)

theorem escape (small : Fintype.card I < Fintype.card Q) :
    ∃ (x : J → Q) (f : J → Q → K), (∀ j, f j (x j) = 1) ∧
      ∀ i, ∑ a, f (d i) a * u i (away (d i) x) a = 0 := by
  have bad := mt (cover_cost d u) (not_le.mpr small)
  push Not at bad
  obtain ⟨x,h⟩ := bad
  have exists_weight (j : J) : ∃ g : Q → K, g (x j) = 1 ∧
      ∀ i, ∑ a, g a * group d u j (away j x) i a = 0 := by
    have miss := h j
    unfold forced at miss
    push Not at miss
    obtain ⟨g,hg,ne⟩ := miss
    refine ⟨fun a => (g (x j))⁻¹ * g a,inv_mul_cancel₀ ne,fun i => ?_⟩
    simp_rw [mul_assoc,← mul_sum]
    rw [show (∑ a, g a * group d u j (away j x) i a) = 0 by
      simpa only [mul_comm] using hg i,mul_zero]
  choose f norm ker using exists_weight
  exact ⟨x,f,norm,fun i => ker (d i) ⟨i,rfl⟩⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Slices

namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Peel
open Finset Slices
open scoped Classical

variable {K Q J : Type} [Field K] [Fintype Q] {S T : Finset J}
  {P R : J → Prop} {u v : (J → Q) → (J → Q) → K}

def run (a : J → Q) (f : J → Q → K) : List J →
    ((J → Q) → (J → Q) → K) → (J → Q) → (J → Q) → K
  | [],g => g
  | j :: l,g => run a f l (step j (a j) (f j) g)

theorem run_sum {I : Type} [Fintype I] (a : J → Q) (f : J → Q → K)
    (l : List J) (g : I → (J → Q) → (J → Q) → K) (x y : J → Q) :
    run a f l (fun x y => ∑ i, g i x y) x y = ∑ i, run a f l (g i) x y := by
  induction l generalizing g with
  | nil => rfl
  | cons j l ih =>
    have e : step j (a j) (f j) (fun x y => ∑ i, g i x y) =
        fun x y => ∑ i, step j (a j) (f j) (g i) x y := by
      funext X Y
      simp only [step,mul_sum]
      rw [sum_comm]
    simp only [run,e]
    exact ih _

theorem run_delta (a : J → Q) (f : J → Q → K) (norm : ∀ j, f j (a j) = 1)
    (l : List J) (nd : l.Nodup) (sub : l.toFinset ⊆ S) :
    run a f l (delta K S) = delta K (S \ l.toFinset) := by
  induction l generalizing S with
  | nil => simp [run]
  | cons j l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have mem : j ∈ S := sub (by simp)
    have incl : l.toFinset ⊆ S.erase j := by
      intro k hk
      exact mem_erase.mpr ⟨fun e => fresh (e ▸ List.mem_toFinset.mp hk),sub (by simp [hk])⟩
    rw [run,show step j (a j) (f j) (delta K S) = delta K (S.erase j) from
      funext fun x => funext fun y => step_delta mem (norm j) x y,ih nd incl]
    congr 1
    ext k
    simp
    tauto

theorem run_product (hu : Local S P R u) (hv : Local S (fun _ => True) (fun k => ¬ R k) v)
    (a : J → Q) (f : J → Q → K) (l : List J) :
    ∃ U V, Local (S \ l.toFinset) P R U ∧
      Local (S \ l.toFinset) (fun _ => True) (fun k => ¬ R k) V ∧
      ∀ x y, run a f l (fun x y => u x y * v x y) x y = U x y * V x y := by
  induction l generalizing S u v with
  | nil => simpa only [List.toFinset_nil,sdiff_empty,run] using
      (show ∃ U V, Local S P R U ∧ Local S (fun _ => True) (fun k => ¬ R k) V ∧
        ∀ x y, u x y * v x y = U x y * V x y from ⟨u,v,hu,hv,fun _ _ => rfl⟩)
  | cons j l ih =>
    obtain ⟨A,B,ha,hb,h⟩ := step_product hu hv j (a j) (f j)
    have rem : S \ (j :: l).toFinset = S.erase j \ l.toFinset := by
      ext k
      simp
      tauto
    rw [rem]
    simp only [run,show step j (a j) (f j) (fun x y => u x y * v x y) =
      (fun x y => A x y * B x y) from funext fun x => funext (h x)]
    exact ih ha hb

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Peel
