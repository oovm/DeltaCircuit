import DeltaCircuitAlgebraicComplexity.ValiantGridSliceRead

/-! Two distinct demand wires yield independent equality tests on their
four endpoints. All other endpoints are pinned before taking tensor powers. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K]

theorem pair_layer (K : Type) [Field K] (i j : Fin d) (ne : i ≠ j)
    (l : List (Fin d)) :
    ∃ w : Bool → Bool → Bool → Bool → Arena d → (block K l).alphabet, EndRead i j w ∧
      ∀ a b x y, (block K l).data (w a b x y) =
        if (i ∈ l → a = b) ∧ (j ∈ l → x = y) then 1 else 0 := by
  induction l with
  | nil =>
    refine ⟨fun _ _ _ _ _ => (),fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,?_⟩
    intro a b x y
    simp only [List.not_mem_nil,false_implies,and_self,↓reduceIte]
    rfl
  | cons e l ih =>
    obtain ⟨w,dep,eq⟩ := ih
    let u (a x : Bool) := if e = i then a else if e = j then x else false
    refine ⟨fun a b x y s => (readLine e true (u a x) (u b y) s,w a b x y s),?_,?_⟩
    · intro a b x y a' b' x' y' s ha hb hx hy
      refine Prod.ext ?_ (dep _ _ _ _ _ _ _ _ _ ha hb hx hy)
      change readLine e true (u a x) (u b y) s = readLine e true (u a' x') (u b' y') s
      simp only [readLine,Bool.not_true,u]
      split_ifs <;> grind
    · intro a b x y
      have test : (demand K e).data (readLine e true (u a x) (u b y)) =
          if u a x = u b y then 1 else 0 := by
        have h := congrArg (fun M : Matrix Bool Bool K => M (u a x) (u b y)) (sample_line K e true)
        exact h.trans Matrix.one_apply
      change (demand K e).data (readLine e true (u a x) (u b y)) *
        (block K l).data (w a b x y) = _
      rw [test,eq]
      simp only [List.mem_cons,u]
      split_ifs <;> simp_all; grind

theorem two_identities (K : Type) [Field K] (i j : Fin d) (ne : i ≠ j) (N : ℕ) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q)
      (w : Q → Q → Q → Q → Arena d → (copies (fullBlock d K) N).alphabet),
      Fintype.card Q = 2^N ∧ EndRead i j w ∧ ∀ a b x y,
        (copies (fullBlock d K) N).data (w a b x y) = if a = b ∧ x = y then 1 else 0 := by
  induction N with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,fun _ _ _ _ _ => (),by simp,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,?_⟩
    rintro ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩
    rfl
  | succ N ih =>
    obtain ⟨Q,fq,dq,w,card,dep,eq⟩ := ih
    obtain ⟨p,left,ev⟩ := pair_layer K i j ne (List.finRange d)
    refine ⟨Bool × Q,inferInstance,inferInstance,fun a b x y s =>
      (p a.1 b.1 x.1 y.1 s,w a.2 b.2 x.2 y.2 s),?_,?_,?_⟩
    · rw [Fintype.card_prod,Fintype.card_bool,card,pow_succ']
    · intro a b x y a' b' x' y' s ha hb hx hy
      exact Prod.ext (left _ _ _ _ _ _ _ _ _ (fun h => congrArg Prod.fst (ha h))
        (fun h => congrArg Prod.fst (hb h)) (fun h => congrArg Prod.fst (hx h))
        (fun h => congrArg Prod.fst (hy h))) (dep _ _ _ _ _ _ _ _ _
        (fun h => congrArg Prod.snd (ha h)) (fun h => congrArg Prod.snd (hb h))
        (fun h => congrArg Prod.snd (hx h)) (fun h => congrArg Prod.snd (hy h)))
    · rintro ⟨a,r⟩ ⟨b,s⟩ ⟨x,t⟩ ⟨y,u⟩
      change (block K (List.finRange d)).data (p a b x y) *
        (copies (fullBlock d K) N).data (w r s t u) = _
      rw [ev,eq]
      simp only [List.mem_finRange,true_implies,Prod.mk.injEq]
      split_ifs <;> simp_all

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
