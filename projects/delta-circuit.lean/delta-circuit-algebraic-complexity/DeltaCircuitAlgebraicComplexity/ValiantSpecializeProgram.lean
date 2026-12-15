import DeltaCircuitAlgebraicComplexity.ValiantSpecializeDemand

/-! Preserve shared intermediate results and the atom condition for branching multiplication. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

variable {σ K L : Type} [Field K] [Field L] {m : Mode} {n : ℕ}

theorem replay_stock {S : Pool σ K} (run : Stock m S n)
    (D : Finset (MvPolynomial σ K)) (sub : (↑D : Set _) ⊆ S) : Demand m D n := by
  induction run generalizing D with
  | initial => exact initial m D (fun _ h => sub h)
  | extend _ e ih =>
    cases e with
    | add a b =>
      apply follow ih D sub a b
      intro R L _ f T u v eu ev hu hv
      exact ⟨u+v,by rw [map_add,eu,ev],by rw [map_add]; exact .add hu hv⟩
    | sub a b =>
      apply follow ih D sub a b
      intro R L _ f T u v eu ev hu hv
      exact ⟨u-v,by rw [map_sub,eu,ev],by rw [map_sub]; exact .sub hu hv⟩
    | mul a b ok =>
      apply follow ih D sub a b
      intro R L _ f T u v eu ev hu hv
      refine ⟨u*v,by rw [map_mul,eu,ev],?_⟩
      rw [map_mul]
      exact .mul hu hv (ok.imp_right (fun old => atom_replay f (ev.symm ▸ old)))

theorem program {q : MvPolynomial σ K} {s : ℕ} (small : Computes m q s)
    (p : MvPolynomial σ ℤ) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (u : MvPolynomial σ L),
      Computes m u s ∧ (u - over L p).support = (q - over K p).support := by
  obtain ⟨S,n,r,out,le⟩ := small
  obtain ⟨U,act⟩ := replay_stock r {q} (by simpa using out)
  let T := U ∪ inverses (q - over K p)
  let R := Algebra.adjoin ℤ (↑T : Set K)
  have inc : (↑T : Set K) ⊆ R := Algebra.subset_adjoin
  let : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite T.finite_toSet
  obtain ⟨L,field,fin,⟨f⟩⟩ := residue R
  obtain ⟨B,run,get⟩ := act R (fun _ hx => inc (mem_union_left _ hx)) L f
  obtain ⟨w,e,hw⟩ := get q (mem_singleton_self _)
  have orig : MvPolynomial.map R.val.toRingHom (w - over R p) = q - over K p := by
    rw [map_sub,e,map_over]
  have kept := preserve f (w - over R p) (by
    rw [orig]
    exact fun _ hx => inc (mem_union_right _ hx))
  rw [orig,map_sub,map_over] at kept
  exact ⟨L,field,fin,_,⟨B,n,run,hw,le⟩,kept⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
