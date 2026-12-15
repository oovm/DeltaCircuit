import DeltaCircuitAlgebraicComplexity.ValiantBranchMenu

/-! Cut arbitrary pool programs using a common set of paid gates. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open MvPolynomial Finset
open scoped Classical

variable {V σ K : Type} [Field K] {b : ℕ} {S : Pool σ K}
  {G : Finset (MvPolynomial σ K)} {menu : Finset (Finset V)}
  (a : σ → V)

theorem covered_run (wide : ∀ U ∈ menu, 2 ≤ U.card)
    (run : Budget.Run (Step .branch) {p | Atom p} S b)
    (all : ∀ p ∈ S, Atom p ∨ p ∈ G) :
    ∀ p ∈ S, Covered a G menu p := by
  induction run with
  | initial => exact fun _ h => covered_atom a wide h
  | @extend S T n k prev step ih =>
    have inc : S ⊆ T := by cases step <;> exact Set.subset_insert ..
    specialize ih (fun p h => all p (inc h))
    cases step with
    | @add x y hx hy =>
      rintro _ (rfl | old)
      · intro U h
        rw [show probe a U (x+y) = probe a U x + probe a U y from
          funext (probe_add a U x y)]
        exact (ih x hx U h).add (ih y hy U h)
      · exact ih _ old
    | @sub x y hx hy =>
      rintro _ (rfl | old)
      · intro U h
        rw [show probe a U (x-y) = probe a U x - probe a U y from
          funext (probe_sub a U x y)]
        exact (ih x hx U h).sub (ih y hy U h)
      · exact ih _ old
    | @mul x y hx _ ok =>
      rintro _ (rfl | old)
      · exact covered_mul a wide (ih x hx) (ok.resolve_left (by intro h; cases h))
          (all _ (Set.mem_insert ..))
      · exact ih _ old

/-- One term per paid gate and cut suffices, including for programs with
cancellation, repeated variables and arbitrarily many uses of an earlier gate. -/
theorem decompose {p : MvPolynomial σ K} {T : Finset V}
    (small : Computes .branch p b) (wide : ∀ U ∈ menu, 2 ≤ U.card)
    (passed : Passed menu T) :
    ∃ G : Finset (MvPolynomial σ K), G.card ≤ b ∧
      Factors a (cut (G := G) (menu := menu)) (left a) T (probe a T p) := by
  obtain ⟨S,n,run,out,cost⟩ := small
  obtain ⟨G,size,all⟩ := stock run
  exact ⟨G,size.trans cost,covered_run a wide run all p out T passed⟩

theorem index_card : Fintype.card (Index G menu) = G.card * menu.card := by
  simp [Index]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
